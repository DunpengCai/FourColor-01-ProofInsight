/-
The positional argument uses the packed layout of the pinned Gonthier/Barish
port. The arithmetic on non-One entries and the block rank follows the
helpers in FourColor/Engine/KempeStep.lean. See SOURCE_ORIGIN.md.
-/
import FourColor.Engine.DPChunk
import FourColorInsight.PackedContract

namespace FourColorInsight

open FourColor FourColor.Engine

/-- Number of positions stored in a positive checkpoint grade. -/
def halfWidth (r k : Nat) : Nat :=
  2 ^ (2 * k - 2) * chooseAux r (2 * k)

/-- Compact checkpoint layout, keeping the fixed grade zero unchanged. -/
def checkpointHalf (r : Nat) (X : List Nat) : List Nat :=
  mapGrades (fun k q => if k == 0 then q else q &&& ones (halfWidth r k)) X


/-- The shift mask agrees exactly with the upstream generator's power mask. -/
theorem checkpointHalf_eq_powMask (r : Nat) (X : List Nat) :
    checkpointHalf r X =
      mapGrades (fun k q => if k == 0 then q else q &&& (2 ^ halfWidth r k - 1)) X := by
  simp only [checkpointHalf, ones_eq]

/-- Final coverage in the compact layout. -/
def coveredHalf (r : Nat) (C H : List Nat) : Bool :=
  covered (checkpointHalf r C) H

private theorem checkpointHalf_bit (r : Nat) (X : List Nat) (k i : Nat) :
    ((checkpointHalf r X).getD k 0).testBit i = true ↔
      (X.getD k 0).testBit i = true ∧ (k = 0 ∨ i < halfWidth r k) := by
  unfold checkpointHalf
  rw [getD_mapGrades _ (fun k => by split <;> simp)]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, and_comm]

private theorem nonOne_cons (c : Color) (t : Colseq) :
    nonOne (c :: t) = nonOne t + (if c = Color1 then 0 else 1) := by
  simp only [nonOne, List.countP_cons]
  cases c <;> simp

private theorem nonOne_cons1 (t : Colseq) : nonOne (Color1 :: t) = nonOne t := by
  rw [nonOne_cons]
  simp

private theorem nonOne_cons_ne {c : Color} (hc : c ≠ Color1) (t : Colseq) :
    nonOne (c :: t) = nonOne t + 1 := by
  rw [nonOne_cons, ite_eq_right hc]

private theorem blockRank_cons_ne {c : Color} (hc : c ≠ Color1) (t : Colseq) (m : Nat) :
    blockRank (c :: t) m = t.length.choose m + blockRank t (m - 1) := by
  cases c
  · simp [blockRank, chooseAux_eq]
  · exact absurd rfl hc
  · simp [blockRank, chooseAux_eq]
  · simp [blockRank, chooseAux_eq]

private theorem swap_nonOne (t : Colseq) : nonOne (permt Eperm132 t) = nonOne t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    rw [permt_cons, nonOne_cons, nonOne_cons, ih]
    cases c <;> simp [permc, palette]

private theorem swap_grade (t : Colseq) : gradeOf (permt Eperm132 t) = gradeOf t := by
  simp only [gradeOf, swap_nonOne]

private theorem block_lt (t : Colseq) : blockRank t (nonOne t) < t.length.choose (nonOne t) := by
  induction t with
  | nil => simp [blockRank, nonOne]
  | cons c t ih =>
    by_cases hc : c = Color1
    · subst hc
      rw [nonOne_cons1]
      simp only [blockRank, List.length_cons]
      exact Nat.lt_of_lt_of_le ih (Nat.choose_le_succ _ _)
    · rw [nonOne_cons_ne hc, blockRank_cons_ne hc, List.length_cons, Nat.choose_succ_succ',
        Nat.add_sub_cancel]
      omega

private theorem swap_codes {t : Colseq} (h0 : Color0 ∉ t) :
    xcode (permt Eperm132 t) + xcode t + 1 = 2 ^ nonOne t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    simp only [List.mem_cons, not_or] at h0
    have e := ih h0.2
    cases c
    · exact absurd rfl h0.1
    · rw [nonOne_cons1]
      simpa only [permt_cons, xcode, permc, palette] using e
    · rw [nonOne_cons_ne (by decide), Nat.pow_succ]
      simp only [permt_cons, xcode, permc, palette]
      omega
    · rw [nonOne_cons_ne (by decide), Nat.pow_succ]
      simp only [permt_cons, xcode, permc, palette]
      omega

private theorem low_iff_row {r : Nat} {t : Colseq} (valid : ValidTrace r t) :
    gpos r t < halfWidth r (gradeOf t) ↔ xcode t / 2 < 2 ^ (2 * gradeOf t - 2) := by
  have hnon := nonOne_eq_two_mul valid
  have blockBound : blockRank t (nonOne t) < chooseAux r (nonOne t) := by
    rw [chooseAux_eq, ← valid.1]
    exact block_lt t
  have chooseEq := congrArg (chooseAux r) hnon
  unfold gpos halfWidth
  rw [← chooseEq]
  constructor
  · intro h
    by_contra! hbad
    have bound := Nat.mul_le_mul_right (chooseAux r (nonOne t)) hbad
    omega
  · intro hq
    have bound := Nat.mul_le_mul_right (chooseAux r (nonOne t)) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at bound
    omega

private theorem fixed_of_nonOne_zero {t : Colseq} (hz : nonOne t = 0) :
    permt Eperm132 t = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    by_cases hc : c = Color1
    · subst c
      rw [nonOne_cons1] at hz
      rw [permt_cons, ih hz]
      rfl
    · rw [nonOne_cons_ne hc] at hz
      omega

/-- Every positive grade orbit has exactly one low-half representative. -/
theorem checkpoint_pos_low_iff_partner_high {r : Nat} {t : Colseq} (valid : ValidTrace r t)
    (hzero : gradeOf t ≠ 0) :
    gpos r t < halfWidth r (gradeOf t) ↔
      halfWidth r (gradeOf (permt Eperm132 t)) ≤ gpos r (permt Eperm132 t) := by
  have hnon := nonOne_eq_two_mul valid
  have hcode := swap_codes valid.2.1
  rw [hnon] at hcode
  have hpower : 2 ^ (2 * gradeOf t) = 2 ^ (2 * gradeOf t - 2) * 4 := by
    rw [← show 2 ^ 2 = (4 : Nat) by decide, ← Nat.pow_add]
    congr 1
    omega
  have rowSum :
      xcode (permt Eperm132 t) / 2 + xcode t / 2 + 1 =
        2 ^ (2 * gradeOf t - 2) * 2 := by
    rw [hpower] at hcode
    omega
  rw [low_iff_row valid, ← not_lt, low_iff_row (validTrace_permuted Eperm132 valid), swap_grade]
  omega

private theorem partner_low {r : Nat} {t : Colseq} (valid : ValidTrace r t) :
    (gradeOf t = 0 ∨ gpos r t < halfWidth r (gradeOf t)) ∨
      (gradeOf (permt Eperm132 t) = 0 ∨
        gpos r (permt Eperm132 t) < halfWidth r (gradeOf (permt Eperm132 t))) := by
  by_cases hzero : gradeOf t = 0
  · exact Or.inl (Or.inl hzero)
  by_cases low : gpos r t < halfWidth r (gradeOf t)
  · exact Or.inl (Or.inr low)
  · exact Or.inr (Or.inr (Nat.lt_of_not_ge (fun h => low ((checkpoint_pos_low_iff_partner_high valid hzero).2 h))))

private theorem den_expand_iff {r : Nat} {H : List Nat} {t : Colseq} :
    den r (expand r H) t ↔ den r H t ∨ den r H (permt Eperm132 t) := by
  refine ⟨den_expand, ?_⟩
  rintro (⟨ht, hb⟩ | h)
  · refine ⟨ht, ?_⟩
    unfold expand
    rw [getD_mapGrades _ (fun k => by rw [tau23Grade_zero]; rfl), Nat.testBit_or, hb]
    rfl
  · obtain ⟨ht, hb⟩ := den_tau23.2 h
    refine ⟨ht, ?_⟩
    unfold tau23 at hb
    rw [getD_mapGrades _ (tau23Grade_zero r)] at hb
    unfold expand
    rw [getD_mapGrades _ (fun k => by rw [tau23Grade_zero]; rfl), Nat.testBit_or, hb]
    exact Bool.or_true _

private theorem covered_iff_bits {C X : List Nat} :
    covered C X = true ↔
      ∀ k i, (C.getD k 0).testBit i = true → (X.getD k 0).testBit i = true := by
  refine ⟨covered_getD, ?_⟩
  induction C generalizing X with
  | nil => simp [covered]
  | cons c cs ih =>
    intro h
    have atHead (i : Nat) (hc : c.testBit i = true) : (X.getD 0 0).testBit i = true :=
      h 0 i (by simpa using hc)
    cases X with
    | nil =>
      simp only [covered, Bool.and_eq_true, Nat.beq_eq]
      constructor
      · apply Nat.eq_of_testBit_eq
        intro i
        cases hb : c.testBit i
        · simp
        · have := atHead i hb; simp at this
      · exact ih (fun k i hi => h (k+1) i (by simpa using hi))
    | cons x xs =>
      simp only [covered, Bool.and_eq_true, Nat.beq_eq]
      constructor
      · apply Nat.eq_of_testBit_eq
        intro i
        cases hb : c.testBit i
        · simp [hb]
        · have hx : x.testBit i = true := by simpa using atHead i hb
          simp [hb, hx]
      · exact ih (fun k i hi => by simpa using h (k+1) i (by simpa using hi))

/-- Checking the low-half representatives suffices for a symmetric contract
set. Any successful check is sound, including for a redundant checkpoint. -/
theorem covered_of_coveredHalf {r : Nat} {C H : List Nat}
    (findTrace : ∀ k i, (C.getD k 0).testBit i = true →
      ∃ t, ValidTrace r t ∧ gradeOf t = k ∧ gpos r t = i)
    (hSwap : ∀ t, den r C t → den r C (permt Eperm132 t))
    (hcheck : coveredHalf r C H = true) :
    covered C (expand r H) = true := by
  unfold coveredHalf at hcheck
  rw [covered_iff_bits] at hcheck ⊢
  intro k i hi
  obtain ⟨t, valid, hgrade, hpos⟩ := findTrace k i hi
  have ht : den r C t := ⟨valid, by simpa [hgrade, hpos] using hi⟩
  have useLow (s : Colseq) (hs : den r C s)
      (low : gradeOf s = 0 ∨ gpos r s < halfWidth r (gradeOf s)) : den r H s :=
    ⟨hs.1, hcheck _ _ ((checkpointHalf_bit r C _ _).2 ⟨hs.2, low⟩)⟩
  have expanded : den r (expand r H) t := den_expand_iff.2 <| by
    rcases partner_low valid with low | low
    · exact Or.inl (useLow t ht low)
    · exact Or.inr (useLow _ (hSwap t ht) low)
  simpa [hgrade, hpos] using expanded.2

/-- A symmetric contract set is covered exactly when its representative
positions are covered by the compact checkpoint. The trace witness premise
excludes out-of-range bit positions. -/
theorem coveredHalf_eq_covered_expand {r : Nat} {C H : List Nat}
    (findTrace : ∀ k i, (C.getD k 0).testBit i = true →
      ∃ t, ValidTrace r t ∧ gradeOf t = k ∧ gpos r t = i)
    (hSwap : ∀ t, den r C t → den r C (permt Eperm132 t))
    (hLow : checkpointHalf r H = H) :
    coveredHalf r C H = covered C (expand r H) := by
  apply Bool.eq_iff_iff.2
  refine ⟨covered_of_coveredHalf findTrace hSwap, ?_⟩
  unfold coveredHalf
  rw [covered_iff_bits, covered_iff_bits]

  intro check k i hi
  obtain ⟨hc, low⟩ := (checkpointHalf_bit r C k i).1 hi
  obtain ⟨t, valid, hgrade, hpos⟩ := findTrace k i hc
  have expanded : den r (expand r H) t :=
    ⟨valid, by simpa [hgrade, hpos] using check k i hc⟩
  rcases den_expand_iff.1 expanded with ht | ht
  · simpa [hgrade, hpos] using ht.2
  · by_cases hz : gradeOf t = 0
    · have hn := nonOne_eq_two_mul valid
      rw [hz] at hn
      have e : permt Eperm132 t = t := fixed_of_nonOne_zero (by omega)
      rw [e] at ht
      simpa [hgrade, hpos] using ht.2
    · have tIsLow : gpos r t < halfWidth r (gradeOf t) := by
        rcases low with hz' | hlo
        · exact absurd (hgrade.trans hz') hz
        · simpa only [hgrade, hpos] using hlo
      have partnerHigh := (checkpoint_pos_low_iff_partner_high valid hz).1 tIsLow
      have htstorage : gradeOf (permt Eperm132 t) = 0 ∨
          gpos r (permt Eperm132 t) < halfWidth r (gradeOf (permt Eperm132 t)) :=
        ((checkpointHalf_bit r H _ _).1 (by simpa only [hLow] using ht.2)).2
      rcases htstorage with hfixed | hsmall
      · exact absurd ((swap_grade t).symm.trans hfixed) hz
      · exact absurd hsmall (Nat.not_lt_of_ge partnerHigh)

/-- Base-3 chunked final check using compact checkpoint coverage. -/
noncomputable def checkFinalHalfB (r s h : Nat) (cnv : NetC) (cpc : Cprog)
    (H : List Nat) : Bool :=
  coveredHalf r (dpP1B r s h cnv cpc) H

/-- The compact checker is an exact replacement for the production final
checker on its validated network, ring size, and emitted checkpoint format. -/
theorem checkFinal_eq_checkFinalHalfB {s : Nat} {cnv : NetC}
    (hOK : netCOK s cnv = true) (r h : Nat) (cpc : Cprog) (H : List Nat)
    (hSpec : CnvSpec r (netOfChunks s cnv)) (hRing : cprsize cpc = r) (hr2 : 2 ≤ r)
    (hLow : checkpointHalf r H = H) :
    checkFinal r (netOfChunks s cnv) cpc H = checkFinalHalfB r s h cnv cpc H := by
  rw [checkFinal_eq_checkFinalB hOK r h cpc H]
  unfold checkFinalB checkFinalHalfB
  rw [dpP1B_eq_dpP1 hOK cpc]
  symm
  apply coveredHalf_eq_covered_expand _ _ hLow
  · intro k i hi
    obtain ⟨hk, hp⟩ := dpP1_split_bit_bound r (netOfChunks s cnv) cpc k i hi
    exact exists_grade_trace hk hp
  · intro t ht
    exact den_dpP1_permt hSpec hRing hr2 Eperm132 ht



/-- A successful compact check proves the original final obligation without
requiring a separate check of the checkpoint's compactness. -/
theorem checkFinal_of_checkFinalHalfB {s : Nat} {cnv : NetC}
    (hOK : netCOK s cnv = true) (r h : Nat) (cpc : Cprog) (H : List Nat)
    (hSpec : CnvSpec r (netOfChunks s cnv)) (hRing : cprsize cpc = r) (hr2 : 2 ≤ r)
    (hcheck : checkFinalHalfB r s h cnv cpc H = true) :
    checkFinal r (netOfChunks s cnv) cpc H = true := by
  rw [checkFinal_eq_checkFinalB hOK r h cpc H]
  unfold checkFinalB
  unfold checkFinalHalfB at hcheck
  rw [dpP1B_eq_dpP1 hOK cpc] at hcheck ⊢
  apply covered_of_coveredHalf _ _ hcheck
  · intro k i hi
    obtain ⟨hk, hp⟩ := dpP1_split_bit_bound r (netOfChunks s cnv) cpc k i hi
    exact exists_grade_trace hk hp
  · intro t ht
    exact den_dpP1_permt hSpec hRing hr2 Eperm132 ht

end FourColorInsight
