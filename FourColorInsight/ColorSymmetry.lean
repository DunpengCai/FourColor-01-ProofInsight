import FourColorInsight.Boundary
import Mathlib.Logic.Equiv.Fintype

namespace FourColorInsight

variable {I V C : Type*}

theorem Ext.permute {G : SimpleGraph V} {boundary : I → V} {β : I → C}
    (h : Ext G boundary β) (π : Equiv.Perm C) : Ext G boundary (π ∘ β) := by
  obtain ⟨c, hc, hβ⟩ := h
  exact ⟨π ∘ c, by intro x y a heq; exact hc a (π.injective heq), fun i => congrArg π (hβ i)⟩

/-- Permuting the entire palette preserves extension, including for the empty boundary. -/
theorem ext_permute_iff (G : SimpleGraph V) (boundary : I → V) (β : I → C)
    (π : Equiv.Perm C) : Ext G boundary β ↔ Ext G boundary (π ∘ β) := by
  constructor
  · exact fun h => h.permute π
  · intro h
    have undone := h.permute π.symm
    have hcomp : π.symm ∘ (π ∘ β) = β := by
      funext i
      exact π.symm_apply_apply (β i)
    exact hcomp ▸ undone

/-- Equality patterns classify the orbits even when some palette colours are unused. -/
theorem samePattern_iff_exists_perm [Finite C] (β γ : I → C) :
    SamePattern β γ ↔ ∃ π : Equiv.Perm C, γ = π ∘ β := by
  classical
  constructor
  · intro h
    let repr (a : Set.range β) : I := Classical.choose a.property
    have hrepr (a : Set.range β) : β (repr a) = a.val := Classical.choose_spec a.property
    let f (a : Set.range β) : C := γ (repr a)
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact (hrepr a).symm.trans (((h (repr a) (repr b)).mpr hab).trans (hrepr b))
    let _ : Finite (Set.range β) := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun a : Set.range β => a.val) f Subtype.val_injective hf
    refine ⟨π, funext fun i => ?_⟩
    let a : Set.range β := ⟨β i, ⟨i, rfl⟩⟩
    exact ((h (repr a) i).mp (hrepr a)).symm.trans (hπ a).symm
  · rintro ⟨π, rfl⟩ i j
    exact ⟨congrArg π, fun h => π.injective h⟩

theorem ext_iff_samePattern [Finite C] (G : SimpleGraph V) (boundary : I → V)
    {β γ : I → C} (h : SamePattern β γ) : Ext G boundary β ↔ Ext G boundary γ := by
  obtain ⟨π, rfl⟩ := (samePattern_iff_exists_perm β γ).mp h
  exact ext_permute_iff G boundary β π

end FourColorInsight

