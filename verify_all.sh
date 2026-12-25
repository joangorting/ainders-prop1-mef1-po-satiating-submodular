#!/usr/bin/env bash
# End-to-end read-only 7-gate deterministic verification pipeline for:
#   "Proportionality, Marginal Envy-Freeness, and Pareto Optimality
#    for Satiating Submodular Goods"
#
# Portable across macOS and Linux. Never modifies files inside this release directory
# (all Lean builds, kernel checks, tamper tests, and PDF checks execute in a temporary
# workspace; exact duplicate-free MANIFEST.sha256 coverage, digests, and start-to-end
# manifest digest continuity are verified before and after).
#
# Modes:
#   ./verify_all.sh                              Run all 7 verification gates end-to-end
#   ./verify_all.sh --check-manifest-only [DIR]  Run only the exact duplicate-free MANIFEST.sha256 validator on DIR
#   ./verify_all.sh --check-ndjson-exports FILE  Run only the exact structural 15-export NDJSON validator on FILE
#
# Optional environment variable:
#   EXPECTED_MANIFEST_SHA256=<64-hex>            If set, require MANIFEST.sha256 to match this exact SHA-256 digest
#
#   [0/7] Initial exact duplicate-free MANIFEST.sha256 coverage + SHA-256 integrity + anchor digest
#   [1/7] Isolated clean Pure Lean v4.36.0 build (`lake --wfail build SatiatingFairness Solution`)
#   [2/7] Strict axiom audit (`CheckAxioms.lean`: all 15 exports strictly [propext, Classical.choice, Quot.sound])
#   [3/7] Kernel 1 replay (`leanchecker --fresh Solution`)
#   [4/7] Structural 15-export NDJSON coverage gate + Kernels 2 & 3 (`nanoda_bin` + `con-ron --verified --jobs=2`)
#   [5/7] Zero-dependency Python exact Fraction & evaluated-Lean auditor (`python3 -O -B verifiers/verify_examples.py`)
#   [6/7] 43-test heterogeneous tamper control suite (`python3 -O -B verifiers/tamper_tests.py`: 40 neg + 3 pos)
#   [7/7] 2-pass deterministic Tectonic PDF check (SOURCE_DATE_EPOCH=1798156800; 0 warnings in stdout+logs, bit-exact SHA-256)
#   [END] Final exact duplicate-free MANIFEST.sha256 coverage + SHA-256 + manifest continuity check
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-${HOME}/.elan}"
export PATH="${ELAN_HOME}/toolchains/leanprover--lean4---v4.36.0/bin:${HOME}/.local/bin:/opt/homebrew/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
CONRON_JOBS="${CONRON_JOBS:-2}"
PDF_EPOCH="1798156800"

ROOT="$(cd "$(dirname "$0")" && pwd -P)"

# Portable SHA-256 helpers (macOS shasum or Linux sha256sum)
sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    sha256sum "$1" | awk '{print $1}'
  fi
}

sha256_check_manifest_dir() {
  local target_dir="$1"
  if command -v shasum >/dev/null 2>&1; then
    (cd "$target_dir" && shasum -a 256 -c MANIFEST.sha256)
  else
    (cd "$target_dir" && sha256sum -c MANIFEST.sha256)
  fi
}

verify_manifest_exact() {
  local target_dir="${1:-$ROOT}"
  python3 -O -B - "$target_dir" <<'PY'
import os, pathlib, re, stat, sys
root = pathlib.Path(sys.argv[1])
mpath = root / "MANIFEST.sha256"
if not mpath.is_file() or mpath.is_symlink():
    sys.exit("ERROR: Missing regular MANIFEST.sha256")
manifest_paths = set()
for ln in mpath.read_text(encoding="utf-8").splitlines():
    if not ln.strip():
        continue
    m = re.fullmatch(r"[0-9a-f]{64}  (.+)", ln)
    if not m:
        sys.exit(f"ERROR: Malformed MANIFEST.sha256 line: {ln!r}")
    rel = m.group(1)
    if rel in manifest_paths:
        sys.exit(f"ERROR: Duplicate MANIFEST.sha256 entry: {rel}")
    manifest_paths.add(rel)

def on_walk_error(err: OSError) -> None:
    sys.exit(f"ERROR: Directory enumeration failed during manifest check: {err}")

actual_paths = set()
for dirpath, dirnames, filenames in os.walk(root, followlinks=False, onerror=on_walk_error):
    dp = pathlib.Path(dirpath)
    if dp != root and not (dirnames or filenames):
        sys.exit(f"ERROR: Empty directory in release: {dp.relative_to(root)}")
    for d in dirnames:
        sub = dp / d
        if sub.is_symlink():
            sys.exit(f"ERROR: Symlink directory in release: {sub.relative_to(root)}")
    for fn in filenames:
        f = dp / fn
        st = f.lstat()
        if stat.S_ISLNK(st.st_mode):
            sys.exit(f"ERROR: Symlink file in release: {f.relative_to(root)}")
        if not stat.S_ISREG(st.st_mode):
            sys.exit(f"ERROR: Non-regular file in release: {f.relative_to(root)}")
        rel = str(f.relative_to(root))
        if rel != "MANIFEST.sha256":
            actual_paths.add(rel)

if actual_paths != manifest_paths:
    sys.exit(f"ERROR: MANIFEST.sha256 coverage mismatch: extra={sorted(actual_paths - manifest_paths)} missing={sorted(manifest_paths - actual_paths)}")
print(f"MANIFEST EXACT COVERAGE PASS ({len(manifest_paths)} files, 0 duplicates, 0 extra, 0 symlinks, 0 empty dirs)")
PY
  sha256_check_manifest_dir "$target_dir"
}

verify_ndjson_exports_exact() {
  local ndjson_file="$1"
  python3 -O -B - "$ndjson_file" <<'PY'
import json, pathlib, sys
expected_decls = [
    "exists_mnw",
    "mnw_is_po",
    "mnw_is_mef1",
    "mef1_implies_prop1",
    "mnw_is_prop1_sharp",
    "mnw_is_prop1",
    "exists_prop1_mef1_po",
    "monotoneClosureMC_spec",
    "monotone_closure_breaks_submodularity",
    "signed_submodular_breaks_mnw_prop1_mef1",
    "unconstrained_signed_submodular_no_prop1",
    "mnw_satiating_breaks_ef1",
    "teac_algorithm1_fails_po_satiating",
    "teac_ratio_step_fails_satiating",
    "prop1_po_recovers_max_cut",
]
expected_tuples = {
    (("str", "SatiatingFairness"), ("str", decl)): f"SatiatingFairness.{decl}"
    for decl in expected_decls
}
p = pathlib.Path(sys.argv[1])
if not p.is_file():
    sys.exit(f"ERROR: Missing NDJSON export file: {p}")

# Explicit structural Lean Name representation: index 0 is Name.anonymous ().
names: dict[int, tuple[tuple[str, object], ...]] = {0: ()}
thm_counts = {tup: 0 for tup in expected_tuples}

for idx, line in enumerate(p.read_text(encoding="utf-8").splitlines()):
    if idx == 0 or not line.strip():
        continue
    rec = json.loads(line)
    if "in" in rec:
        nid = rec["in"]
        if not isinstance(nid, int) or nid <= 0:
            sys.exit(f"ERROR: Invalid name index in NDJSON line {idx + 1}: {nid!r}")
        if nid in names:
            sys.exit(f"ERROR: Duplicate name index {nid} in NDJSON line {idx + 1}")
        if "str" in rec and "num" not in rec:
            body = rec["str"]
            pre = body.get("pre")
            val = body.get("str")
            if not isinstance(pre, int) or pre not in names or not isinstance(val, str):
                sys.exit(f"ERROR: Invalid str name record at NDJSON line {idx + 1}: {rec!r}")
            names[nid] = names[pre] + (("str", val),)
        elif "num" in rec and "str" not in rec:
            body = rec["num"]
            pre = body.get("pre")
            val = body.get("i")
            if not isinstance(pre, int) or pre not in names or not isinstance(val, int):
                sys.exit(f"ERROR: Invalid num name record at NDJSON line {idx + 1}: {rec!r}")
            names[nid] = names[pre] + (("num", val),)
        else:
            sys.exit(f"ERROR: Malformed name record at NDJSON line {idx + 1}: {rec!r}")
    elif "thm" in rec:
        thm = rec["thm"]
        nid = thm.get("name")
        if not isinstance(nid, int) or nid not in names:
            sys.exit(f"ERROR: Theorem record references undefined name index {nid!r} at line {idx + 1}")
        nm_tuple = names[nid]
        if nm_tuple in thm_counts:
            thm_counts[nm_tuple] += 1

missing = [expected_tuples[k] for k, v in thm_counts.items() if v == 0]
dup = [expected_tuples[k] for k, v in thm_counts.items() if v > 1]
if missing:
    sys.exit(f"ERROR: Missing exported theorem record(s) in NDJSON: {missing}")
if dup:
    sys.exit(f"ERROR: Duplicate exported theorem record(s) in NDJSON: {dup}")
print(f"NDJSON EXPORT COVERAGE PASS: all {len(expected_tuples)}/{len(expected_tuples)} headline theorems present exactly once (structural Name tuples)")
PY
}

# Sub-command dispatch so tamper_tests.py exercises the exact production validators directly
if [ "${1:-}" = "--check-manifest-only" ]; then
  verify_manifest_exact "${2:-$ROOT}"
  exit 0
fi
if [ "${1:-}" = "--check-ndjson-exports" ]; then
  if [ -z "${2:-}" ]; then
    echo "ERROR: --check-ndjson-exports requires a file path" >&2
    exit 1
  fi
  verify_ndjson_exports_exact "$2"
  exit 0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/satiating_fairness_verify.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# Portable timing helper (macOS BSD time -l, GNU time -v, or shell fallback)
run_timed() {
  local logfile="$1"
  shift
  if [ "$(uname -s)" = "Darwin" ] && [ -x /usr/bin/time ]; then
    /usr/bin/time -l "$@" > "$logfile" 2>&1
  elif [ -x /usr/bin/time ] && /usr/bin/time -v true >/dev/null 2>&1; then
    /usr/bin/time -v "$@" > "$logfile" 2>&1
  else
    "$@" > "$logfile" 2>&1
  fi
}

for tool in lean lake leanchecker leanexport nanoda_bin con-ron tectonic python3; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "ERROR: Required prerequisite \`$tool\` not found on PATH" >&2
    exit 1
  fi
done
if ! command -v shasum >/dev/null 2>&1 && ! command -v sha256sum >/dev/null 2>&1; then
  echo "ERROR: Neither \`shasum\` nor \`sha256sum\` found on PATH" >&2
  exit 1
fi

echo "=== [0/7] Initial exact MANIFEST.sha256 verification ==="
verify_manifest_exact "$ROOT"
INIT_MANIFEST_SHA256="$(sha256_file "$ROOT/MANIFEST.sha256")"
if [ -n "${EXPECTED_MANIFEST_SHA256:-}" ] && [ "$INIT_MANIFEST_SHA256" != "$EXPECTED_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 digest mismatch! got=$INIT_MANIFEST_SHA256 expected=$EXPECTED_MANIFEST_SHA256" >&2
  exit 1
fi
echo "MANIFEST ANCHOR SHA-256 = $INIT_MANIFEST_SHA256"

echo ""
echo "=== [1/7] Isolated clean Pure Lean v4.36.0 build (lake --wfail build SatiatingFairness Solution) ==="
LEAN_WORK="$TMP_DIR/lean"
cp -R "$ROOT/lean" "$LEAN_WORK"
rm -rf "$LEAN_WORK/.lake"
(cd "$LEAN_WORK" && run_timed "$TMP_DIR/lake_build.log" lake --wfail build SatiatingFairness Solution)
grep -E "Build completed|real|Elapsed|maximum resident|Maximum resident" "$TMP_DIR/lake_build.log" || true
set +e
grep -iE "warning:|sorry" "$TMP_DIR/lake_build.log"
lake_grep_rc=$?
set -e
if [ "$lake_grep_rc" -eq 0 ]; then
  echo "ERROR: Unexpected warning or sorry in lake build log!" >&2
  exit 1
elif [ "$lake_grep_rc" -ne 1 ]; then
  echo "ERROR: grep failed while scanning lake build log (exit code $lake_grep_rc)!" >&2
  exit 1
fi

echo ""
echo "=== [2/7] Strict axiom audit (CheckAxioms.lean) ==="
(cd "$LEAN_WORK" && lake env lean CheckAxioms.lean) > "$TMP_DIR/axioms.txt"
cat "$TMP_DIR/axioms.txt"
python3 -O -B - "$TMP_DIR/axioms.txt" <<'PY'
import pathlib, re, sys
txt = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
expected = {
    "SatiatingFairness.exists_mnw",
    "SatiatingFairness.mnw_is_po",
    "SatiatingFairness.mnw_is_mef1",
    "SatiatingFairness.mef1_implies_prop1",
    "SatiatingFairness.mnw_is_prop1_sharp",
    "SatiatingFairness.mnw_is_prop1",
    "SatiatingFairness.exists_prop1_mef1_po",
    "SatiatingFairness.monotoneClosureMC_spec",
    "SatiatingFairness.monotone_closure_breaks_submodularity",
    "SatiatingFairness.signed_submodular_breaks_mnw_prop1_mef1",
    "SatiatingFairness.unconstrained_signed_submodular_no_prop1",
    "SatiatingFairness.mnw_satiating_breaks_ef1",
    "SatiatingFairness.teac_algorithm1_fails_po_satiating",
    "SatiatingFairness.teac_ratio_step_fails_satiating",
    "SatiatingFairness.prop1_po_recovers_max_cut",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.S):
    found[m.group(1)] = {x.strip() for x in m.group(2).split(",") if x.strip()}
if set(found.keys()) != expected:
    sys.exit(f"ERROR: Axiom audit theorem mismatch: found={sorted(found.keys())} expected={sorted(expected)}")
for k, v in found.items():
    if not v.issubset(allowed):
        sys.exit(f"ERROR: Disallowed axioms in {k}: {sorted(v - allowed)}")
print("AXIOM AUDIT PASS: all 15 exported theorems use strictly standard axioms [propext, Classical.choice, Quot.sound]")
PY

echo ""
echo "=== [3/7] Kernel 1 replay (leanchecker --fresh Solution) ==="
(cd "$LEAN_WORK" && run_timed "$TMP_DIR/leanchecker.log" lake env leanchecker --fresh Solution)
grep -E "real|Elapsed|maximum resident|Maximum resident" "$TMP_DIR/leanchecker.log" || true
echo "LEANCHECKER PASS"

echo ""
echo "=== [4/7] Structural 15-export NDJSON coverage + Kernels 2 & 3 (nanoda_bin + con-ron --verified --jobs=$CONRON_JOBS) ==="
(cd "$LEAN_WORK" && lake env leanexport Solution -- \
  SatiatingFairness.exists_mnw \
  SatiatingFairness.mnw_is_po \
  SatiatingFairness.mnw_is_mef1 \
  SatiatingFairness.mef1_implies_prop1 \
  SatiatingFairness.mnw_is_prop1_sharp \
  SatiatingFairness.mnw_is_prop1 \
  SatiatingFairness.exists_prop1_mef1_po \
  SatiatingFairness.monotoneClosureMC_spec \
  SatiatingFairness.monotone_closure_breaks_submodularity \
  SatiatingFairness.signed_submodular_breaks_mnw_prop1_mef1 \
  SatiatingFairness.unconstrained_signed_submodular_no_prop1 \
  SatiatingFairness.mnw_satiating_breaks_ef1 \
  SatiatingFairness.teac_algorithm1_fails_po_satiating \
  SatiatingFairness.teac_ratio_step_fails_satiating \
  SatiatingFairness.prop1_po_recovers_max_cut \
  > "$TMP_DIR/solution.ndjson")

verify_ndjson_exports_exact "$TMP_DIR/solution.ndjson"

cat > "$TMP_DIR/nanoda.json" <<JSON
{
  "export_file_path": "$TMP_DIR/solution.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSON
run_timed "$TMP_DIR/nanoda.log" nanoda_bin "$TMP_DIR/nanoda.json"
grep -E "Checked|axiom|real|Elapsed|maximum resident|Maximum resident" "$TMP_DIR/nanoda.log" || true
grep -q "Checked .* declarations with no errors" "$TMP_DIR/nanoda.log"
echo "NANODA PASS"

run_timed "$TMP_DIR/conron.log" con-ron --verified --jobs="$CONRON_JOBS" "$TMP_DIR/solution.ndjson"
grep -E "con-ron:|real|Elapsed|maximum resident|Maximum resident" "$TMP_DIR/conron.log" || true
grep -q "con-ron: accepted .* declarations (--verified)" "$TMP_DIR/conron.log"
echo "CON-RON PASS"

echo ""
echo "=== [5/7] Zero-dependency Python exact Fraction & evaluated-Lean auditor (python3 -O -B) ==="
python3 -O -B "$ROOT/verifiers/verify_examples.py" "$ROOT" --lean-work-dir "$LEAN_WORK"

echo ""
echo "=== [6/7] 43-test heterogeneous tamper control suite (python3 -O -B) ==="
python3 -O -B "$ROOT/verifiers/tamper_tests.py" --lean-work-dir "$LEAN_WORK" --ndjson "$TMP_DIR/solution.ndjson"

echo ""
echo "=== [7/7] 2-pass deterministic Tectonic PDF check (SOURCE_DATE_EPOCH=$PDF_EPOCH; 0 warnings in stdout+logs) ==="
PDF_TMP="$TMP_DIR/pdf_check"
mkdir -p "$PDF_TMP"
cp "$ROOT/paper/prop1_mef1_po_satiating_submodular.tex" "$PDF_TMP/"
(
  cd "$PDF_TMP"
  SOURCE_DATE_EPOCH="$PDF_EPOCH" tectonic -X compile --keep-logs prop1_mef1_po_satiating_submodular.tex > "$TMP_DIR/tec1.out" 2>&1
  cp prop1_mef1_po_satiating_submodular.log "$TMP_DIR/tec1.log"
  h1="$(sha256_file prop1_mef1_po_satiating_submodular.pdf)"
  SOURCE_DATE_EPOCH="$PDF_EPOCH" tectonic -X compile --keep-logs prop1_mef1_po_satiating_submodular.tex > "$TMP_DIR/tec2.out" 2>&1
  cp prop1_mef1_po_satiating_submodular.log "$TMP_DIR/tec2.log"
  h2="$(sha256_file prop1_mef1_po_satiating_submodular.pdf)"
  href="$(sha256_file "$ROOT/paper/prop1_mef1_po_satiating_submodular.pdf")"
  set +e
  grep -iE "warning:|overfull|underfull" "$TMP_DIR/tec1.out" "$TMP_DIR/tec2.out" "$TMP_DIR/tec1.log" "$TMP_DIR/tec2.log"
  pdf_grep_rc=$?
  set -e
  if [ "$pdf_grep_rc" -eq 0 ]; then
    echo "ERROR: LaTeX warnings or overfull/underfull boxes detected in Tectonic output or logs!" >&2
    exit 1
  elif [ "$pdf_grep_rc" -ne 1 ]; then
    echo "ERROR: grep failed while scanning Tectonic output/log files (exit code $pdf_grep_rc)!" >&2
    exit 1
  fi
  if [ "$h1" != "$h2" ] || [ "$h1" != "$href" ]; then
    echo "ERROR: PDF determinism mismatch! h1=$h1 h2=$h2 ref=$href" >&2
    exit 1
  fi
  echo "PDF DETERMINISM PASS (both passes stdout+logs: 0 warnings, 0 overfull/underfull boxes; 2/2 bit-exact SHA-256 = $h1)"
)

echo ""
echo "=== [END] Final exact MANIFEST.sha256 verification + digest continuity ==="
verify_manifest_exact "$ROOT"
FINAL_MANIFEST_SHA256="$(sha256_file "$ROOT/MANIFEST.sha256")"
if [ "$FINAL_MANIFEST_SHA256" != "$INIT_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 changed during verification! init=$INIT_MANIFEST_SHA256 final=$FINAL_MANIFEST_SHA256" >&2
  exit 1
fi
echo "MANIFEST CONTINUITY PASS (pre == post SHA-256 = $FINAL_MANIFEST_SHA256)"

echo ""
echo "=== ALL 7/7 VERIFICATION GATES + 3 INDEPENDENT KERNELS + STRUCTURAL 15-EXPORT COVERAGE + EXACT MANIFEST PASSED ==="
