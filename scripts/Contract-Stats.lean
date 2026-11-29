import FourColor.Reducibility.Nets6
import FourColor.Reducibility.Nets10
import FourColor.Reducibility.Nets14
import FourColor.CfReducible
import FourColorInsight.HalfCoverage

open FourColor FourColor.Engine FourColorInsight Lean Elab Command

-- These counts are diagnostics for the actual generated contract bitsets. The
-- benchmark proof closes by the kernel's original/half equality, not these counts.
private def countBits : Nat → Nat → Nat → Nat
  | 0, _, bits => (BitVec.ofNat 64 bits).cpop.toNat
  | fuel + 1, width, bits =>
    if bits == 0 then 0
    else if width ≤ 64 then (BitVec.ofNat 64 bits).cpop.toNat
    else
      let cut := width / 2
      let high := bits >>> cut
      let low := bits ^^^ (high <<< cut)
      countBits fuel cut low + countBits fuel (width - cut) high

private def popCount (bits : Nat) : Nat :=
  let width := bits.log2 + 1
  countBits width.log2 width bits

private def emit (label : String) (r : Nat) (cfg : Name) : CommandElabM Unit := do
  let cfgExpr := mkConst cfg
  let cprogTy := mkConst ``Cprog
  let (cp, cpc?) ← liftTermElabM do
    let cp ← Gen.evalClosed Cprog cprogTy (mkApp (mkConst ``Config.cfprog) cfgExpr)
    let contractTy := mkApp (mkConst ``Option [0]) cprogTy
    let cpc? ← Gen.evalClosed (Option Cprog) contractTy (mkApp (mkConst ``contractProg) cfgExpr)
    return (cp, cpc?)
  let some cpc := cpc? | throwError "missing contract for {label}"
  if cprsize cpc != r || cprsize cp != r then
    throwError "unexpected ring size for {label}"
  let cnv ← liftCoreM (Gen.netOfConst (Gen.ringDeclName "cnvNet" r))
  let all := dpP1 r cnv cpc
  let representatives := checkpointHalf r all
  let count (rows : List Nat) := rows.foldl (fun n row => n + popCount row) 0
  let slots := (List.range (ngrades r)).foldl
    (fun n k => n + if k = 0 then gsize r k else halfWidth r k) 0
  IO.println s!"{label},{r},{all.length},{representatives.length},{gtotal r},{slots},{count all},{count representatives}"

run_cmd do
  IO.println "configuration,ring,full_grade_tests,half_grade_tests,full_layout_slots,half_layout_slots,full_contract_traces,half_contract_representatives"
  emit "Cf001" 6 ``cf001
  emit "Cf009" 10 ``cf009
  emit "Cf511" 14 ``cf511
