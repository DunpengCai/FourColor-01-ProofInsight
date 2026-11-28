import FourColorInsight.UpstreamAdapter

namespace FourColorInsight

open FourColor

private theorem pairmap_inj_from_head (head : Color) (xs ys : Colseq)
    (h : pairmap addc head xs = pairmap addc head ys) : xs = ys := by
  induction xs generalizing head ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [pairmap_cons] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [pairmap_cons] at h
    | cons y ys =>
      rw [pairmap_cons, pairmap_cons, List.cons.injEq] at h
      have xy := addcI head h.1
      subst y
      exact congrArg (List.cons x) (ih x ys h.2)

private theorem ptrace_inj_from_head {a : Color} {xs ys : Colseq}
    (h : ptrace (a :: xs) = ptrace (a :: ys)) : a :: xs = a :: ys :=
  congrArg (List.cons a) (pairmap_inj_from_head a xs ys h)

/-- When both first edge differences are nonzero, the normalized partial trace
identifies exactly the palette-permutation orbit of the vertex colour sequence. -/
theorem eptrace_eq_iff_recolour_of_proper {a b : Color} {xs ys : Colseq}
    (ha : properTrace (ptrace (a :: xs)) = true)
    (hb : properTrace (ptrace (b :: ys)) = true) :
    eptrace (a :: xs) = eptrace (b :: ys) ↔
      ∃ f : Color → Color, Function.Injective f ∧ (a :: xs).map f = b :: ys := by
  constructor
  · intro eq
    obtain ⟨g, hg⟩ := etail_perm (ptrace (a :: xs)) ha
    obtain ⟨h, hh⟩ := etail_perm (ptrace (b :: ys)) hb
    have ht : permt g (ptrace (a :: xs)) = permt h (ptrace (b :: ys)) :=
      hg.trans ((congrArg (List.cons Color1) eq).trans hh.symm)
    obtain ⟨e, he⟩ := compose_permt (invEperm h) g (ptrace (a :: xs))
    have ht' : permt e (ptrace (a :: xs)) = ptrace (b :: ys) := by
      rw [he, ht, permt_inv]
    let shift := addc b (e a)
    let f (c : Color) := addc shift (e c)
    have head : f a = b := addcK b (e a)
    have trace' : ptrace ((a :: xs).map f) = ptrace (b :: ys) := by
      have mapped : (a :: xs).map f = (permt e (a :: xs)).map (addc shift) := by
        rw [permt, List.map_map]
        rfl
      rw [mapped, ptrace_addc, ptrace_permt, ht']
    have map_eq : (a :: xs).map f = b :: ys := by
      rw [List.map_cons, head] at trace' ⊢
      exact ptrace_inj_from_head trace'
    exact ⟨f, (addcI shift).comp (permc_inj e), map_eq⟩
  · rintro ⟨f, hf, he⟩
    rw [← he]
    exact (eptrace_inj _ hf).symm

/-- The nonzero first-difference hypothesis cannot be dropped. These lists
have different equality patterns and the same normalized partial trace. -/
theorem improper_eptrace_collision :
    eptrace [Color0, Color0, Color0] = eptrace [Color0, Color0, Color1] ∧
      ¬ ∃ f : Color → Color,
        ([Color0, Color0, Color0] : Colseq).map f = [Color0, Color0, Color1] := by
  constructor
  · decide
  · rintro ⟨f, eq⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at eq
    exact (by decide : Color0 ≠ Color1) (eq.1.symm.trans eq.2.2.1)

end FourColorInsight


