/-
Copyright (c) 2026. Lean 4 port of the Coq/Rocq formal proof of the Four Color Theorem
by Georges Gonthier (math-comp/fourcolor).
Original Coq development: (c) 2006-2018 Microsoft Corporation and Inria, CeCILL-B.
-/
/- Generated from pinned FourColor/Engine/Gen.lean by generate_production.py. -/
import FourColor.Engine.Gen
import FourColorInsight.HalfCoverage

open Lean Elab Command Meta

/-- Select the half-coverage proof for the final production certificate check. -/
register_option engine.gen.halfCoverage : Bool := {
  defValue := false
  descr := "use the certified half-coverage final check"
}

namespace FourColorInsight

open FourColor FourColor.Engine FourColor.Engine.Gen

/-- Syntax of `#engine_certify_with_final cfNNN` and `#engine_certify_with_final cfNNN (rounds := k)`. -/
syntax (name := engineCertifyWithFinal) "#engine_certify_with_final " ident
  (" (" &"rounds" " := " num ")")? : command

/-- `#engine_certify_with_final cfNNN`: compute and kernel-check the certificate of the configuration
`cfNNN` (see the module documentation). -/
@[command_elab engineCertifyWithFinal] def elabEngineCertifyWithFinal : CommandElab := fun stx => do
  let cfId := stx[1]
  let kOpt? : Option Nat :=
    if stx[2].getNumArgs > 0 then stx[2][3].isNatLit? else none
  let opts ← getOptions
  let useHalfCoverage := engine.gen.halfCoverage.get opts
  let verbose ← isVerbose opts
  let budget := engine.gen.memBudget.get opts
  let cfName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo cfId
  let base := cfId.getId.eraseMacroScopes.getString!
  let ns ← getCurrNamespace
  let dn (s : String) : Name := ns ++ Name.mkSimple s!"{base}_{s}"
  let some ctrName ← liftCoreM <| resolveConst? `FourColor.contractProg
    | throwError "#engine_certify_with_final: FourColor.contractProg not found (import FourColor.CfContract)"
  let cfE := mkConst cfName
  let cprogTy := mkConst ``Cprog
  let optCprogTy := mkApp (mkConst ``Option [0]) cprogTy
  -- the configuration program and the contract program (compiled code)
  let tStart ← IO.monoMsNow
  let (cp, cpc?) ← liftTermElabM do
    let cp ← evalClosed Cprog cprogTy (mkApp (mkConst ``Config.cfprog) cfE)
    let cpc? ← evalClosed (Option Cprog) optCprogTy (mkApp (mkConst ctrName) cfE)
    return (cp, cpc?)
  let some cpc := cpc? | throwError "#engine_certify_with_final: contractProg {cfName} = none"
  let r := cprsize cp
  unless 2 ≤ r do throwError "#engine_certify_with_final: ring size {r} < 2"
  unless cprsize cpc == r do
    throwError "#engine_certify_with_final: the contract program has ring size {cprsize cpc} ≠ {r}"
  let tauN := ringDeclName "tauNet" r
  let cnvN := ringDeclName "cnvNet" r
  let tauSpecN := ringDeclName "tauSpec" r
  let cnvSpecN := ringDeclName "cnvSpec" r
  let tauCN := ringDeclName "tauNetC" r
  let cnvCN := ringDeclName "cnvNetC" r
  let tauOKN := ringDeclName "tauNetOK" r
  let cnvOKN := ringDeclName "cnvNetOK" r
  for nm in [tauSpecN, cnvSpecN, tauOKN, cnvOKN] do
    unless (← getEnv).contains nm do
      throwError "#engine_certify_with_final: {nm} not found (import FourColor.Reducibility.Nets{r})"
  let tau ← liftCoreM <| netOfConst tauN
  let cnv ← liftCoreM <| netOfConst cnvN
  -- native run: coloring DP, rounds until the contract traces are covered
  let k := kOpt?.getD (roundsPerStep r budget)
  unless 0 < k do throwError "#engine_certify_with_final: rounds per step must be positive"
  let P := dpP1 r cnv cp
  let C := dpP1 r cnv cpc
  let mut X := P
  let mut n := 0
  let mut ckpts : Array (List Nat) := #[lowHalf r P]
  let mut steps : Array Nat := #[]
  let mut last := 0
  while !covered C X do
    if n ≥ maxRounds then
      throwError "#engine_certify_with_final: contract traces not covered after {maxRounds} rounds"
    X := round r tau X
    n := n + 1
    if n - last == k then
      ckpts := ckpts.push (lowHalf r X)
      steps := steps.push k
      last := n
  if n != last then
    ckpts := ckpts.push (lowHalf r X)
    steps := steps.push (n - last)
  -- sanity: the checkpoints expand to the computed sets (all of them are `τ23`-closed)
  unless expand r ckpts[0]! == P do
    throwError "#engine_certify_with_final: the coloring traces are not Color2/Color3-symmetric"
  if n > 0 then
    unless expand r ckpts.back! == X do
      throwError "#engine_certify_with_final: the last round output is not Color2/Color3-symmetric"
  let tNative ← msSince tStart
  -- declarations
  let rE := mkNatLit r
  let tauE := mkConst tauN
  let cnvE := mkConst cnvN
  let cpcN := dn "cpc"
  let cpcE := mkConst cpcN
  let natListTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let hN (i : Nat) : Name := dn s!"H{i}"
  let expandH (i : Nat) : Expr := mkApp2 (mkConst ``expand) rE (mkConst (hN i))
  let nsteps := steps.size
  let mut times : Array String := #[]
  liftCoreM <| addDataDef cpcN cprogTy (mkCprogLit cpc)
  -- cfNNN_ctr : contractProg cfNNN = some cfNNN_cpc
  let someCpc := mkApp2 (mkConst ``Option.some [0]) cprogTy cpcE
  let t ← IO.monoMsNow
  liftCoreM <| addThm (dn "ctr")
    (mkApp3 (mkConst ``Eq [1]) optCprogTy (mkApp (mkConst ctrName) cfE) someCpc)
    (mkApp2 (mkConst ``Eq.refl [1]) optCprogTy someCpc)
  times := times.push s!"ctr {← msSince t}"
  -- cfNNN_rc : cprsize cfNNN_cpc = r
  liftCoreM <| addThm (dn "rc")
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp (mkConst ``cprsize) cpcE) rE)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE)
  -- checkpoints
  let mut ckBytes : Nat := 0
  for i in [0:ckpts.size] do
    let H := ckpts[i]!
    ckBytes := ckBytes + H.foldl (fun a h => a + (bitLen h + 7) / 8) 0
    liftCoreM <| addDataDef (hN i) natListTy (mkNatListLit H)
  -- The kernel-heavy checks are proved through their chunked versions (`CheckChunk.lean`):
  -- `(eq : lhs = rhs).trans (Eq.refl true : rhs = true)`, the kernel evaluating `rhs`.
  let sE := mkNatLit chunkLog
  let dpHE := mkNatLit dpChunkDigits
  let tauCE := mkConst tauCN
  let cnvCE := mkConst cnvCN
  let viaChunks (lhs rhs eq : Expr) : Expr :=
    mkAppN (mkConst ``Eq.trans [1]) #[mkConst ``Bool, lhs, rhs, mkConst ``true, eq, reflTrue]
  -- cfNNN_init : checkInit r cnvNet<r> cfNNN.cfprog cfNNN_H0 = true
  let cfprogE := mkApp (mkConst ``Config.cfprog) cfE
  let initLhs := mkApp4 (mkConst ``checkInit) rE cnvE cfprogE (mkConst (hN 0))
  let t ← IO.monoMsNow
  liftCoreM <| addThm (dn "init") (mkEqTrue initLhs)
    (viaChunks initLhs
      (mkAppN (mkConst ``checkInitB) #[rE, sE, dpHE, cnvCE, cfprogE, mkConst (hN 0)])
      (mkAppN (mkConst ``checkInit_eq_checkInitB)
        #[sE, cnvCE, mkConst cnvOKN, rE, dpHE, cfprogE, mkConst (hN 0)]))
  times := times.push s!"init {← msSince t}"
  -- cfNNN_step<i> : checkStep r tauNet<r> k cfNNN_H<i> cfNNN_H<i+1> = true
  for i in [0:nsteps] do
    let kE := mkNatLit steps[i]!
    let Hi := mkConst (hN i)
    let Hi' := mkConst (hN (i + 1))
    let stepLhs := mkApp5 (mkConst ``checkStep) rE tauE kE Hi Hi'
    let t ← IO.monoMsNow
    liftCoreM <| addThm (dn s!"step{i}") (mkEqTrue stepLhs)
      (viaChunks stepLhs (mkAppN (mkConst ``checkStepB) #[rE, sE, tauCE, kE, Hi, Hi'])
        (mkAppN (mkConst ``checkStep_eq_checkStepB) #[sE, tauCE, mkConst tauOKN, rE, kE, Hi, Hi']))
    times := times.push s!"step{i} {← msSince t}"
  -- cfNNN_final : checkFinal r cnvNet<r> cfNNN_cpc cfNNN_H<n> = true
  let Hn := mkConst (hN nsteps)
  let finalLhs := mkApp4 (mkConst ``checkFinal) rE cnvE cpcE Hn
  let t ← IO.monoMsNow
  let finalProof ← if useHalfCoverage then do
    let (proof, _) ← liftTermElabM <| applyByName ``FourColorInsight.checkFinal_of_checkFinalHalfB
      [(`s, sE), (`cnv, cnvCE), (`hOK, mkConst cnvOKN), (`r, rE), (`h, dpHE), (`cpc, cpcE),
       (`H, Hn), (`hSpec, mkConst cnvSpecN), (`hRing, mkConst (dn "rc")), (`hcheck, reflTrue)] sideProof
    pure proof
  else
    pure (viaChunks finalLhs
      (mkAppN (mkConst ``checkFinalB) #[rE, sE, dpHE, cnvCE, cpcE, Hn])
      (mkAppN (mkConst ``checkFinal_eq_checkFinalB)
        #[sE, cnvCE, mkConst cnvOKN, rE, dpHE, cpcE, Hn]))
  liftCoreM <| addThm (dn "final") (mkEqTrue finalLhs) finalProof
  times := times.push s!"final {← msSince t}"
  -- cfNNN_reach : ReachN r tauNet<r> (expand r cfNNN_H0) (expand r cfNNN_H<n>)
  let reachTy (i j : Nat) : Expr := mkApp4 (mkConst ``ReachN) rE tauE (expandH i) (expandH j)
  let mut reach : Expr := mkApp3 (mkConst ``ReachN.refl) rE tauE (expandH nsteps)
  if nsteps > 0 then
    let stepPf (i : Nat) : Expr :=
      mkApp6 (mkConst ``reachN_of_checkStep) rE tauE (mkNatLit steps[i]!) (mkConst (hN i))
        (mkConst (hN (i + 1))) (mkConst (dn s!"step{i}"))
    reach := stepPf (nsteps - 1)
    for i' in [0:nsteps - 1] do
      let i := nsteps - 2 - i'
      reach := mkAppN (mkConst ``ReachN.trans)
        #[rE, tauE, expandH i, expandH (i + 1), expandH nsteps, stepPf i, reach]
  liftCoreM <| addThm (dn "reach") (reachTy 0 nsteps) reach
  -- cfNNN_reducible, if `cfreducible_of_engine` is available
  let engN? ← liftCoreM do
    match ← (observing (realizeGlobalConstNoOverload (mkIdent `cfreducible_of_engine))) with
    | .ok n => pure (some n)
    | .error _ => resolveConst? `FourColor.cfreducible_of_engine
  match engN? with
  | none =>
    logWarning m!"#engine_certify_with_final: cfreducible_of_engine not found; {dn "reducible"} not added"
  | some engN =>
    let (val, ty) ← liftTermElabM <| applyByName engN
      [(`cf, cfE), (`r, rE), (`tau, tauE), (`cnv, cnvE), (`htau, mkConst tauSpecN),
       (`hcnv, mkConst cnvSpecN), (`cpc, cpcE), (`hctr, mkConst (dn "ctr")),
       (`hrc, mkConst (dn "rc")), (`H0, mkConst (hN 0)), (`Hn, mkConst (hN nsteps)),
       (`hinit, mkConst (dn "init")), (`hreach, mkConst (dn "reach")),
       (`hfinal, mkConst (dn "final"))] sideProof
    let t ← IO.monoMsNow
    liftCoreM <| addThm (dn "reducible") ty val
    times := times.push s!"reducible {← msSince t}"
  logInfo m!"{cfName}: ring {r}, {n} rounds, {nsteps} checkpoint steps of ≤ {k} rounds, \
    {ckpts.size} checkpoints ({ckBytes} bytes)"
  if verbose then
    let finalMode := if useHalfCoverage then "half" else "full"
    logInfo m!"{cfName}: final coverage mode {finalMode}"
    logInfo m!"{cfName}: native {tNative} ms; kernel (ms): {" ".intercalate times.toList}"

end FourColorInsight
