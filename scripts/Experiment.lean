import FourColorInsight.NormalizedObligation

open FourColor

private def colourings : Nat → List Colseq
  | 0 => [[]]
  | n + 1 => [Color0, Color1, Color2, Color3].flatMap fun c =>
      (colourings n).map (List.cons c)

private def equalityPattern (xs : Colseq) : List (List Bool) :=
  xs.map fun x => xs.map (x == ·)

private def countKeys [BEq α] (key : Colseq → α) (xs : List Colseq) : IO (Nat × Nat) := do
  let t ← IO.monoNanosNow
  let count := (xs.map key).eraseDups.length
  pure (count, (← IO.monoNanosNow) - t)

def main : IO Unit := do
  IO.println "n,total,proper,pattern_all,trace_all,pattern_proper,trace_proper,pattern_ns,trace_ns,raw_cyclic,normalized_cyclic,raw_cyclic_ns,normalized_cyclic_ns"
  for n in [2, 3, 4, 5, 6] do
    let all := colourings n
    let proper := all.filter (properTrace ∘ ptrace)
    let (a, _) ← countKeys equalityPattern all
    let (b, _) ← countKeys eptrace all
    let (c, t) ← countKeys equalityPattern proper
    let (d, s) ← countKeys eptrace proper
    if c != d then throw (IO.userError s!"orbit count mismatch at n={n}")
    let (raw, rawNs) ← countKeys trace all
    let (normalized, normalizedNs) ← countKeys (FourColorInsight.normalizeTrace ∘ trace) all
    IO.println s!"{n},{all.length},{proper.length},{a},{b},{c},{d},{t},{s},{raw},{normalized},{rawNs},{normalizedNs}"


