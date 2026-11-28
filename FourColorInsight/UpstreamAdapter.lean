import FourColorInsight.ColorSymmetry
import FourColor.Coloring
import Mathlib.Data.List.OfFn

namespace FourColorInsight

open FourColor

/-- Restrict a dart colouring predicate to the finite sequence of positions of a ring. -/
def DartExt {D : Type*} (P : (D → Color) → Prop) (r : List D)
    (β : Fin r.length → Color) : Prop :=
  ∃ k : D → Color, P k ∧ ∀ i, k (r.get i) = β i

/-- Map the whole extension spectrum to the actual cyclic edge difference trace. -/
def TraceImage {D : Type*} (P : (D → Color) → Prop) (r : List D) (et : Colseq) : Prop :=
  ∃ β : Fin r.length → Color, DartExt P r β ∧ et = trace (List.ofFn β)

theorem traceImage_iff {D : Type*} (P : (D → Color) → Prop) (r : List D) (et : Colseq) :
    TraceImage P r et ↔ ∃ k : D → Color, P k ∧ et = trace (r.map k) := by
  have ofFn_apply (k : D → Color) : List.ofFn (fun i => k (r.get i)) = r.map k :=
    List.ofFn_getElem_eq_map r k
  constructor
  · rintro ⟨β, ⟨k, hk, hb⟩, htrace⟩
    exact ⟨k, hk, htrace.trans (congrArg trace (congrArg List.ofFn (funext hb).symm |>.trans (ofFn_apply k)))⟩
  · rintro ⟨k, hk, htrace⟩
    exact ⟨fun i => k (r.get i), ⟨k, hk, fun _ => rfl⟩,
      htrace.trans (congrArg trace (ofFn_apply k).symm)⟩

theorem ringTrace_iff_extension_image {D : Type*} (G : Hypermap D) (r : List D) (et : Colseq) :
    G.RingTrace r et ↔ TraceImage G.Coloring r et :=
  (traceImage_iff G.Coloring r et).symm

theorem contractTrace_iff_extension_image {D : Type*} (G : Hypermap D)
    (cc r : List D) (et : Colseq) :
    G.CcRingTrace cc r et ↔ TraceImage (G.CcColoring cc) r et :=
  (traceImage_iff (G.CcColoring cc) r et).symm

/-- The existing normalized partial trace is constant on boundary permutation orbits. -/
theorem normalized_partial_trace_eq_of_pattern {n : Nat} {β γ : Fin n → Color}
    (h : SamePattern β γ) : eptrace (List.ofFn β) = eptrace (List.ofFn γ) := by
  obtain ⟨π, rfl⟩ := (samePattern_iff_exists_perm β γ).mp h
  rw [← List.map_ofFn]
  exact (eptrace_inj (List.ofFn β) π.injective).symm

/-- Replace both trace predicates in the actual upstream C-reducibility obligation. -/
theorem cReducible_iff_extension_coclosure {D : Type*} (G : Hypermap D) (r cc : List D) :
    G.CReducible r cc ↔ G.ValidContract r cc ∧
      ∀ et, TraceImage (G.CcColoring cc) r.reverse et →
        KempeCoclosure (TraceImage G.Coloring r.reverse) et := by
  have mapTrace : TraceImage G.Coloring r.reverse = G.RingTrace r.reverse :=
    funext fun et => propext (ringTrace_iff_extension_image G r.reverse et).symm
  have contractTrace : TraceImage (G.CcColoring cc) r.reverse = G.CcRingTrace cc r.reverse :=
    funext fun et => propext (contractTrace_iff_extension_image G cc r.reverse et).symm
  rw [mapTrace, contractTrace]
  exact ⟨fun h => ⟨h.toValidContract, h.coclosure⟩, fun ⟨h, hc⟩ => ⟨h, hc⟩⟩

end FourColorInsight
