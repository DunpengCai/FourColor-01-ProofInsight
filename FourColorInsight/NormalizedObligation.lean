import FourColorInsight.TraceOrbit
import FourColor.Engine.SetLevel

namespace FourColorInsight

open FourColor

/-- Choose the common normalization on proper-headed traces and keep every
improper-headed trace unchanged so the sentinel loses no obligations. -/
def normalizeTrace (et : Colseq) : Colseq :=
  if properTrace et then Color1 :: etail et else et

/-- For proper-headed traces the normalized key identifies the exact orbit
under edge permutations. -/
theorem normalizeTrace_eq_iff_permt {s t : Colseq}
    (hs : properTrace s = true) (ht : properTrace t = true) :
    normalizeTrace s = normalizeTrace t ↔ ∃ g : EdgePerm, permt g s = t := by
  constructor
  · intro eq
    obtain ⟨g, hg⟩ := etail_perm s hs
    obtain ⟨h, hh⟩ := etail_perm t ht
    have equal : permt g s = permt h t := by
      rw [hg, hh]
      simpa [normalizeTrace, hs, ht] using eq
    obtain ⟨p, hp⟩ := compose_permt (invEperm h) g s
    exact ⟨p, by rw [hp, equal, permt_inv]⟩
  · rintro ⟨g, rfl⟩
    simp [normalizeTrace, hs, proper_permt, etail_permt]

/-- Normalizing an individual input preserves the actual Kempe co-closure
test for any target trace predicate. -/
theorem coclosure_normalize_iff (P : Colseq → Prop) (et : Colseq) :
    KempeCoclosure P (normalizeTrace et) ↔ KempeCoclosure P et := by
  unfold normalizeTrace
  split
  next h =>
    obtain ⟨g, hg⟩ := etail_perm et h
    rw [← hg]
    exact Engine.kempeCoclosure_permt g
  next _ => rfl

/-- Project a predicate to the normalized traces of its witnesses. -/
def NormalizedImage (P : Colseq → Prop) (normalized : Colseq) : Prop :=
  ∃ raw, P raw ∧ normalizeTrace raw = normalized

/-- The actual upstream condition has the same truth value when the contract
side is indexed by its distinct normalized traces. The map-side predicate and
valid contract condition retain their meanings. -/
theorem cReducible_iff_normalized_extension_image {D : Type*} (G : Hypermap D)
    (r cc : List D) :
    G.CReducible r cc ↔ G.ValidContract r cc ∧
      ∀ et, NormalizedImage (TraceImage (G.CcColoring cc) r.reverse) et →
        KempeCoclosure (TraceImage G.Coloring r.reverse) et := by
  rw [cReducible_iff_extension_coclosure]
  constructor
  · rintro ⟨valid, proof⟩
    refine ⟨valid, ?_⟩
    rintro _ ⟨raw, hraw, rfl⟩
    exact (coclosure_normalize_iff _ raw).mpr (proof raw hraw)
  · rintro ⟨valid, proof⟩
    refine ⟨valid, fun raw hraw => ?_⟩
    exact (coclosure_normalize_iff _ raw).mp (proof _ ⟨raw, hraw, rfl⟩)

end FourColorInsight

