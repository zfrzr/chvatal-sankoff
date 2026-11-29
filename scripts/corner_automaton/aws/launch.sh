#!/usr/bin/env bash
# Run corner-mem + independent corner_checker unattended on one AWS EC2 instance (default:
# r7a.16xlarge — 64 vCPU, 512 GiB RAM, Standard On-Demand quota, ~$4.85/h), with results in S3.
#
#   ./launch.sh quota      show Standard On-Demand vCPU quota and request TYPE's vCPUs if lower
#   ./launch.sh setup      ensure the private S3 bucket and EC2 instance profile exist
#   ./launch.sh launch     launch a run (asks for confirmation; costs money)
#   ./launch.sh status     show instance state and recent console progress lines
#   ./launch.sh results    list S3 outputs and fetch manifest/logs to ./runs/RUN/
#   ./launch.sh terminate  terminate the instance and delete its EBS volumes
#
# Settings (environment):
#   REGION=us-east-2   TYPE=r7a.16xlarge   MAX_HOURS=36   KEEP=0   COMMIT=main
#   W_HALF=13          LOG2_S=30           TOL=1e-8       PARTS=512
#   EBS_GB=1200        (scratch gp3 volume for BFS/index/ckpt/ecert on EBS-only instances like r7a)
#   RUN=<UTC>-<TYPE>-w<W_HALF>   KEY_NAME=   FORCE=1   YES=1
set -euo pipefail
REGION=${REGION:-us-east-2}; TYPE=${TYPE:-r7a.16xlarge}; MAX_HOURS=${MAX_HOURS:-36}
KEEP=${KEEP:-0}; COMMIT=${COMMIT:-main}
W_HALF=${W_HALF:-13}; LOG2_S=${LOG2_S:-30}; TOL=${TOL:-1e-8}; PARTS=${PARTS:-512}
EBS_GB=${EBS_GB:-1200}
here="$(cd "$(dirname "$0")" && pwd)"; idfile="$here/.instance-id"; runfile="$here/.run"
aws() { command aws --region "$REGION" "$@"; }
account() { aws sts get-caller-identity --query Account --output text; }
bucket() { echo "${BUCKET:-rowauto-$(account)-$REGION}"; }
ROLE=rowauto-run

case "$TYPE" in
  x*) qname="Running On-Demand X instances";;
  [acdhimrtz]*) qname="Running On-Demand Standard (A, C, D, H, I, M, R, T, Z) instances";;
  *) echo "No quota name known for $TYPE"; exit 1;;
esac
need() { aws ec2 describe-instance-types --instance-types "$TYPE" --query 'InstanceTypes[0].VCpuInfo.DefaultVCpus' --output text; }
quota() { aws service-quotas list-service-quotas --service-code ec2 \
    --query "Quotas[?QuotaName=='$qname'].[QuotaCode,Value]" --output text; }

setup() {
  local b; b=$(bucket)
  if ! aws s3api head-bucket --bucket "$b" > /dev/null 2>&1; then
    aws s3api create-bucket --bucket "$b" \
      $([ "$REGION" = us-east-1 ] || echo --create-bucket-configuration LocationConstraint="$REGION") > /dev/null
    echo "created bucket $b"
  fi
  if ! aws iam get-role --role-name "$ROLE" > /dev/null 2>&1; then
    aws iam create-role --role-name "$ROLE" --description "corner/rowauto runs in $b" \
      --assume-role-policy-document '{"Version":"2012-10-17","Statement":[{"Effect":"Allow",
        "Principal":{"Service":"ec2.amazonaws.com"},"Action":"sts:AssumeRole"}]}' > /dev/null
    echo "created role $ROLE"
  fi
  aws iam put-role-policy --role-name "$ROLE" --policy-name s3-rowauto --policy-document "{
    \"Version\":\"2012-10-17\",\"Statement\":[
    {\"Effect\":\"Allow\",\"Action\":\"s3:GetObject\",\"Resource\":\"arn:aws:s3:::$b/src-*\"},
    {\"Effect\":\"Allow\",\"Action\":[\"s3:GetObject\",\"s3:PutObject\",\"s3:DeleteObject\",
      \"s3:AbortMultipartUpload\",\"s3:ListMultipartUploadParts\"],\"Resource\":\"arn:aws:s3:::$b/runs/*\"},
    {\"Effect\":\"Allow\",\"Action\":\"s3:ListBucket\",\"Resource\":\"arn:aws:s3:::$b\",
      \"Condition\":{\"StringLike\":{\"s3:prefix\":[\"runs/*\"]}}}]}"
  if ! aws iam get-instance-profile --instance-profile-name "$ROLE" > /dev/null 2>&1; then
    aws iam create-instance-profile --instance-profile-name "$ROLE" > /dev/null
    aws iam add-role-to-instance-profile --instance-profile-name "$ROLE" --role-name "$ROLE"
    sleep 15
  fi
}

case "${1:-}" in
quota)
  read -r code val < <(quota); need=$(need)
  echo "$qname in $REGION: ${val%.*} vCPUs (need $need for $TYPE)"
  if [ "${val%.*}" -lt "$need" ]; then
    open=$(aws service-quotas list-requested-service-quota-change-history-by-quota --service-code ec2 \
      --quota-code "$code" --query "RequestedQuotas[?Status=='PENDING' || Status=='CASE_OPENED'].[Status,DesiredValue,Id]" \
      --output text)
    if [ -n "$open" ]; then echo "Open request (status, desired vCPUs, id): $open"; exit 0; fi
    aws service-quotas request-service-quota-increase --service-code ec2 --quota-code "$code" \
      --desired-value "$need" --query 'RequestedQuota.[Status,Id]' --output text
    echo "Increase requested. Rerun ./launch.sh quota to check."
  fi ;;
setup) setup ;;
launch)
  read -r code val < <(quota); need=$(need)
  [ "${val%.*}" -ge "$need" ] || [ -n "${FORCE:-}" ] || { echo "Quota too low (${val%.*} < $need): run ./launch.sh quota (FORCE=1 lets AWS decide)"; exit 1; }
  [ -f "$idfile" ] && { echo "An instance is already recorded in $idfile"; exit 1; }
  setup
  b=$(bucket); RUN=${RUN:-$(date -u +%Y%m%d-%H%M)-$TYPE-w$W_HALF}
  ami=$(aws ssm get-parameter --name /aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id \
        --query Parameter.Value --output text)
  sha=$(git -C "$here" rev-parse --verify "$COMMIT^{commit}")
  key=src-$sha.tar.gz
  aws s3api head-object --bucket "$b" --key "$key" > /dev/null 2>&1 \
    || git -C "$(git -C "$here" rev-parse --show-toplevel)" archive --format=tar.gz "$sha" \
       | aws s3 cp - "s3://$b/$key" --only-show-errors
  esc() { printf '%s' "$1" | sed 's/[&|\\]/\\&/g'; }
  ud=$(mktemp)
  sed -e "s|@MAX_HOURS@|$MAX_HOURS|g" -e "s|@KEEP@|$KEEP|g" -e "s|@COMMIT@|$sha|g" \
      -e "s|@W_HALF@|$W_HALF|g" -e "s|@LOG2_S@|$LOG2_S|g" -e "s|@TOL@|$(esc "$TOL")|g" \
      -e "s|@PARTS@|$PARTS|g" -e "s|@REGION@|$REGION|g" -e "s|@BUCKET@|$b|g" \
      -e "s|@RUN@|$(esc "$RUN")|g" "$here/userdata.sh" > "$ud"
  if grep -q "@[A-Z_]*@" "$ud"; then echo "Unfilled field in user data:"; grep -o "@[A-Z_]*@" "$ud"; exit 1; fi
  echo "About to launch $TYPE in $REGION (AMI $ami), on demand, for at most $MAX_HOURS hours."
  echo "  target     W=$((2*W_HALF)) (w=$W_HALF), S=2^$LOG2_S, TOL=$TOL, PARTS=$PARTS"
  echo "  scratch    ${EBS_GB} GB gp3 EBS (16000 IOPS, 1000 MB/s) + local NVMe if present"
  echo "  commit     $sha"
  echo "  run        $RUN -> s3://$b/runs/$RUN/"
  if [ "${YES:-}" = 1 ]; then echo "YES=1: launching without asking"
  else read -r -p "Type yes to launch: " ok; [ "$ok" = yes ] || exit 1; fi
  id=$(aws ec2 run-instances --image-id "$ami" --instance-type "$TYPE" --user-data "file://$ud" \
        --iam-instance-profile Name="$ROLE" ${KEY_NAME:+--key-name "$KEY_NAME"} \
        --instance-initiated-shutdown-behavior stop \
        --metadata-options HttpTokens=required \
        --block-device-mappings \
          'DeviceName=/dev/sda1,Ebs={VolumeSize=50,VolumeType=gp3,DeleteOnTermination=true}' \
          "DeviceName=/dev/sdf,Ebs={VolumeSize=$EBS_GB,VolumeType=gp3,Iops=16000,Throughput=1000,DeleteOnTermination=true}" \
        --tag-specifications "ResourceType=instance,Tags=[{Key=Name,Value=corner-$RUN}]" \
        --query 'Instances[0].InstanceId' --output text)
  echo "$id" > "$idfile"; echo "$RUN" > "$runfile"
  echo "Launched $id. Check with ./launch.sh status; results with ./launch.sh results" ;;
status)
  id=$(cat "$idfile")
  aws ec2 describe-instances --instance-ids "$id" --query 'Reservations[0].Instances[0].[State.Name,LaunchTime]' --output text
  aws ec2 get-console-output --instance-id "$id" --latest --output text \
    | grep -E "CORNER|BFS|level=|EfIndex|sweep|it=|CERTIFIED|PASS|FAIL|panicked|error|uploaded" | tail -30 || true ;;
results)
  RUN=${RUN:-$(cat "$runfile")}; b=$(bucket); out="$here/runs/$RUN"
  aws s3 ls --recursive --human-readable "s3://$b/runs/$RUN/"
  mkdir -p "$out"
  aws s3 cp --recursive --only-show-errors --exclude "*.ecert" --exclude "*.efidx" --exclude "*.ckpt" \
    "s3://$b/runs/$RUN/" "$out/"
  [ -f "$out/manifest.txt" ] && cat "$out/manifest.txt" ;;
terminate)
  id=$(cat "$idfile")
  aws ec2 terminate-instances --instance-ids "$id" --query 'TerminatingInstances[0].CurrentState.Name' --output text
  rm -f "$idfile" ;;
*) sed -n 2,17p "$0" ;;
esac
