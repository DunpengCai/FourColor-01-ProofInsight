import FourColor.Engine.ColorDP
import FourColor.Engine.SuccSpec

namespace FourColorInsight

open FourColor FourColor.Engine

private theorem goff_le_of_le {r a b : Nat} (h : a ≤ b) : goff r a ≤ goff r b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change goff r a ≤ goff r (a + n) + gsize r (a + n)
    exact (ih (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

/-- Every in-range bit of a packed grade represents a valid trace in that grade. -/
theorem exists_grade_trace {r k i : Nat} (hk : k < ngrades r) (hi : i < gsize r k) :
    ∃ t, ValidTrace r t ∧ gradeOf t = k ∧ gpos r t = i := by
  have hnext : goff r (k + 1) ≤ gtotal r := goff_le_of_le hk
  have hstep (j : Nat) : goff r (j + 1) = goff r j + gsize r j := rfl
  have hlt : goff r k + i < gtotal r := by rw [hstep] at hnext; omega
  obtain ⟨t, ht, htpos⟩ := exists_cpos hlt
  have htrace := gpos_lt ht
  have hteq : goff r (gradeOf t) + gpos r t = goff r k + i := htpos
  have hgrade : gradeOf t = k := by
    rcases Nat.lt_trichotomy (gradeOf t) k with h | h | h
    · have hle := goff_le_of_le (r := r) (show gradeOf t + 1 ≤ k from h)
      rw [hstep] at hle
      omega
    · exact h
    · have hle := goff_le_of_le (r := r) (show k + 1 ≤ gradeOf t from h)
      rw [hstep] at hle
      omega
  rw [hgrade] at hteq
  exact ⟨t, ht, hgrade, by omega⟩

private theorem splitAux_bit_bound (r n offset x k i : Nat)
    (h : ((splitGAux r n offset x).getD k 0).testBit i = true) :
    k < n ∧ i < gsize r (offset + k) := by
  induction n generalizing offset x k with
  | zero => simp [splitGAux] at h
  | succ n ih =>
    cases k with
    | zero =>
      simp only [splitGAux, List.getD_cons_zero, Nat.testBit_land, testBit_ones,
        Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨Nat.zero_lt_succ _, by simpa using h.2⟩
    | succ k =>
      simp only [splitGAux, List.getD_cons_succ] at h
      have h' := ih (offset + 1) (x >>> gsize r offset) k h
      exact ⟨Nat.succ_lt_succ h'.1, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h'.2⟩

/-- The production dynamic program has no populated bits outside its trace layout. -/
theorem dpP1_split_bit_bound (r : Nat) (cnv : Net) (cp : Cprog) (k i : Nat)
    (h : ((dpP1 r cnv cp).getD k 0).testBit i = true) :
    k < ngrades r ∧ i < gsize r k := by
  unfold dpP1 splitG at h
  simpa using splitAux_bit_bound r (ngrades r) 0 _ k i h

/-- Edge-colour permutations preserve the packed-layout validity conditions. -/
theorem validTrace_permuted {r : Nat} {t : Colseq} (p : EdgePerm) (ht : ValidTrace r t) :
    ValidTrace r (permt p t) :=
  ⟨by simp [permt, ht.1], by rw [memc0_permt]; exact ht.2.1,
    by rw [sumt_permt, ht.2.2, permc0]⟩

private theorem ringTraces_permuted {cp : Cprog} {t : Colseq} (p : EdgePerm) (ht : RingTraces cp t) :
    RingTraces cp (permt p t) := by
  rcases ht with ⟨colour, proper, rfl⟩
  refine ⟨fun d => p (colour d), (cpmap cp).pointee.coloring_inj (permc_inj p) proper, ?_⟩
  rw [← trace_permt]
  simp [permt, List.map_map, Function.comp_def]

/-- Coverage of an actual dynamic program trace is invariant under edge-colour permutations. -/
theorem den_dpP1_permt {r : Nat} {cnv : Net} {cp : Cprog} (hs : CnvSpec r cnv)
    (hRing : cprsize cp = r) (hr2 : 2 ≤ r) (p : EdgePerm) {t : Colseq}
    (ht : den r (dpP1 r cnv cp) t) : den r (dpP1 r cnv cp) (permt p t) := by
  rcases (den_dpP1 hs hRing hr2).mp ht with ⟨valid, reachable⟩
  have hTrace := (ringTraces_iff_cpReach cp t).mpr reachable
  exact (den_dpP1 hs hRing hr2).mpr ⟨validTrace_permuted p valid,
    (ringTraces_iff_cpReach cp _).mp (ringTraces_permuted p hTrace)⟩

end FourColorInsight
