#!/bin/bash
# Cloud-init script for an unattended balanced corner-automaton run (corner-mem + corner_checker).
exec > >(tee -a /var/log/corner-boot.log /dev/console) 2>&1
set -Eeuxo pipefail
shutdown -h +$((@MAX_HOURS@ * 60))
export DEBIAN_FRONTEND=noninteractive HOME=/root AWS_DEFAULT_REGION=@REGION@
S3=s3://@BUCKET@/runs/@RUN@
tok=$(curl -sS -X PUT http://169.254.169.254/latest/api/token -H "X-aws-ec2-metadata-token-ttl-seconds: 300")
md() { curl -sS -H "X-aws-ec2-metadata-token: $tok" "http://169.254.169.254/latest/meta-data/$1"; }
IID=$(md instance-id); ITYPE=$(md instance-type)
mkdir -p /var/log/corner /data
touch /var/log/corner-boot.log.start

cat > /usr/local/bin/corner-finish <<EOF
#!/bin/bash
exec 8> /run/corner-finish.lock; flock -n 8 || exit 0
exec >> /dev/console 2>&1
st="\$1"; echo "CORNER \$st \$(date -u)"
W=\$((2 * @W_HALF@))
cert="/data/w\${W}.ecert"
certsum=none; ok=1
if [ -f "\$cert" ]; then
  sha256sum "\$cert" > /run/cert.sha & p=\$!
  aws s3 cp "\$cert" "$S3/w\${W}.ecert" --only-show-errors || ok=0
  wait \$p; certsum=\$(cut -d' ' -f1 /run/cert.sha)
else
  # Upload index/ckpt on timeout so a follow-up run can resume
  [ -f "/data/w\${W}.efidx" ] && aws s3 cp "/data/w\${W}.efidx" "$S3/ck/" --only-show-errors || true
  [ -f "/data/w\${W}.ckpt" ]  && aws s3 cp "/data/w\${W}.ckpt"  "$S3/ck/" --only-show-errors || true
fi
{ echo "status:      \$st"
  echo "run:         @RUN@"
  echo "commit:      @COMMIT@"
  echo "instance:    $IID $ITYPE @REGION@"
  echo "target:      W=\$W (w=@W_HALF@) S=2^@LOG2_S@ TOL=@TOL@"
  echo "time:        \$(date -u -d @\$(stat -c %Y /var/log/corner-boot.log.start) +%FT%TZ) to \$(date -u +%FT%TZ)"
  echo "machine:     \$(lscpu | sed -nE 's/^Model name: +//p' | head -1), \$(nproc) threads, \$(free -g | awk 'NR==2{print \$2}') GiB"
  echo "solver:      \$(grep -E 'CERTIFIED' /var/log/corner/solve.log 2>/dev/null | tail -1)"
  echo "checker:     \$(cat /var/log/corner/check.log 2>/dev/null | tr '\n' ' ')"
  echo "certificate: \${cert} \$([ -f "\$cert" ] && stat -c %s "\$cert" || echo 0) bytes sha256 \$certsum"
} > /var/log/corner/manifest.txt
aws s3 cp /var/log/corner/manifest.txt "$S3/" --only-show-errors || ok=0
aws s3 sync /var/log/corner "$S3/logs/$IID/" --only-show-errors || ok=0
aws s3 cp /var/log/corner-boot.log "$S3/logs/$IID/" --only-show-errors || ok=0
[ \$ok = 1 ] && echo "CORNER uploaded to $S3/" || echo "CORNER upload FAILED"
sync
[ "@KEEP@" = "1" ] || shutdown -h now
EOF
chmod +x /usr/local/bin/corner-finish
trap '/usr/local/bin/corner-finish "FAILED (line $LINENO)"; exit 1' ERR
( sleep $(( @MAX_HOURS@ * 3600 - 1800 )); /usr/local/bin/corner-finish "STOPPED (hard limit)" ) < /dev/null > /dev/null 2>&1 &

apt-get -o DPkg::Lock::Timeout=600 update -y
apt-get -o DPkg::Lock::Timeout=600 install -y build-essential mdadm curl unzip xfsprogs
curl -sSfo /tmp/awscli.zip https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip
unzip -q /tmp/awscli.zip -d /tmp && /tmp/aws/install > /dev/null
aws configure set default.s3.max_concurrent_requests 32
aws configure set default.s3.multipart_chunksize 256MB
echo always > /sys/kernel/mm/transparent_hugepage/enabled

# Mount local NVMe if available; otherwise mount the attached gp3 data EBS volume.
devs=$(lsblk -dn -o NAME,MODEL | awk '/Instance Storage/{print "/dev/"$1}')
n=$(echo $devs | wc -w); scratch=
if [ "$n" -ge 2 ]; then mdadm --create /dev/md0 --run --level=0 --raid-devices="$n" $devs; scratch=/dev/md0
elif [ "$n" -eq 1 ]; then scratch=$devs
else
  rootdev=$(lsblk -no PKNAME "$(findmnt -no SOURCE /)" | head -1)
  scratch=$(lsblk -dn -o NAME,TYPE | awk -v r="$rootdev" '$2=="disk" && $1!=r {print "/dev/"$1; exit}')
fi
if [ -n "$scratch" ]; then mkfs.xfs -f "$scratch"; mount "$scratch" /data; fi
df -h /data

curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
. /root/.cargo/env
mkdir -p /root/lean
aws s3 cp s3://@BUCKET@/src-@COMMIT@.tar.gz - | tar xz -C /root/lean

cd /root/lean/scripts/corner_automaton/corner-mem
RUSTFLAGS="-C target-cpu=native" cargo build --release
SELFTEST=1 ./target/release/corner-mem

cd /root/lean/scripts/corner_automaton/checker
g++ -O3 -march=native -fopenmp -std=c++17 -o corner_checker corner_checker.cpp
./test_checker.sh

W=$((2 * @W_HALF@))
# Resume from S3 checkpoint/index if present
aws s3 sync "$S3/ck/" /data/ --only-show-errors || true

echo "CORNER starting solve W=$W (w=@W_HALF@) PARTS=@PARTS@"
PARTS=@PARTS@ INDEX="/data/w${W}.efidx" CKPT="/data/w${W}.ckpt" \
  CERT="/data/w${W}.ecert" WORK_DIR="/data/bfs_w${W}" \
  /root/lean/scripts/corner_automaton/corner-mem/target/release/corner-mem \
    @W_HALF@ @LOG2_S@ @TOL@ 2>&1 | tee /var/log/corner/solve.log

rm -rf "/data/bfs_w${W}"
echo "CORNER starting independent corner_checker on /data/w${W}.ecert"
/root/lean/scripts/corner_automaton/checker/corner_checker "/data/w${W}.ecert" \
  2>&1 | tee /var/log/corner/check.log

trap - ERR
/usr/local/bin/corner-finish FINISHED
