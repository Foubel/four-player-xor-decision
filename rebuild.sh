#!/usr/bin/env bash
# Clean package build using fresh local Git checkouts of pinned upstream revisions.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export GIT_TERMINAL_PROMPT=0
export GIT_ALLOW_PROTOCOL=file LAKE_NO_CACHE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
unset LEAN_PATH
export SRC=${1:?Use a Mathlib checkout including its Lake dependencies}
export DEST=${2:?Use a fresh destination directory}
out=${3:?Output directory for logs}
mkdir -p "$out" "$DEST"
out=$(cd "$out" && pwd)
export SRC=$(cd "$SRC" && pwd)
export DEST=$(cd "$DEST" && pwd)
export MATHLIB_CACHE_DIR=$DEST/cache
mkdir "$DEST/project"
cp -R Decision4.lean Bridge.lean Xor4 Xor4.lean Bits Bits.lean lakefile.toml lake-manifest.json Checks.lean lean-toolchain *Tests.lean replay.py clean.py "$DEST/project/"
cd "$DEST/project"
test ! -e .lake
find . -type f | LC_ALL=C sort | xargs sha256sum > "$out/inputs.sha256"
python3 - <<'PY'
import os,json,subprocess as sp
from pathlib import Path
src=Path(os.environ['SRC']).resolve()
for m in json.load(open("lake-manifest.json"))['packages']:
 name=m['name']
 dest=Path(".lake/packages")/name
 repo=src if name=='mathlib' else src/'.lake/packages'/name
 def read(*args):return sp.check_output(['git',*args],cwd=repo).decode().strip()
 assert read('rev-parse','HEAD')==m['rev'], name
 sp.run(['git','clone','--shared','--quiet','--no-checkout',str(repo),str(dest)],check=True)
 sp.run(['git','remote','set-url','origin',m['url']],cwd=dest,check=True)
 sp.run(['git','checkout','-q',m['rev']],cwd=dest,check=True)
 assert not sp.check_output(['git','status','--porcelain'],cwd=dest)
 print(name,m['rev'],flush=True)
 for fld in ['lib']:
  old=repo/'.lake/build'/fld
  if old.exists():
   (dest/'.lake/build').mkdir(parents=True,exist_ok=True)
   (dest/'.lake/build'/fld).symlink_to(old.resolve(),target_is_directory=True)
PY
lake --version
df -h .
lake env python3 -B clean.py > "$out/build.log" 2>&1 || { tail -c 1500 "$out/build.log"; exit 1; }
tail -2 "$out/build.log"
lake env lean Checks.lean > "$out/checks.log" 2>&1 || { tail -c 1500 "$out/checks.log"; exit 1; }
grep -c 'depends on axioms\|does not depend on any axioms' "$out/checks.log"
for test in *Tests.lean; do
  echo "Testing: $test"
  lake env lean "$test" > "$out/${test%.lean}.log" 2>&1 || { tail -c 1500 "$out/${test%.lean}.log"; exit 1; }
  tail -1 "$out/${test%.lean}.log"
done
lake env lean Bits.lean > "$out/rebuild.log" 2>&1
echo "OK: rechecked Bits.lean"
sha256sum --quiet -c "$out/inputs.sha256"
echo 'Verified input checksums.'
lake env python3 -B replay.py final --mod Decision4 --thm $(sed -n 's/^#print axioms //p' Checks.lean) --log "$out/terms" --jobs 2 --ram --xz > "$out/replay.log" 2>&1
tail -7 "$out/replay.log"
