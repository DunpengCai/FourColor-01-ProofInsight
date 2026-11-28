import FourColorInsight.ColorSymmetry

namespace FourColorInsight

variable {V C : Type*}

/-- The common boundary as vertices of the left induced graph. -/
def leftBoundary {A B : Set V} : ↥(A ∩ B) → A := fun x => ⟨x, x.property.1⟩

/-- The common boundary as vertices of the right induced graph. -/
def rightBoundary {A B : Set V} : ↥(A ∩ B) → B := fun x => ⟨x, x.property.2⟩

/-- A covering split with no edges between the two exclusive vertex sets. -/
structure CoverSplit (G : SimpleGraph V) (A B : Set V) : Prop where
  cover : ∀ x, x ∈ A ∨ x ∈ B
  noCross : ∀ ⦃x y⦄, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y

private theorem CoverSplit.edge_in_piece {G : SimpleGraph V} {A B : Set V}
    (s : CoverSplit G A B) {x y : V} (a : G.Adj x y) :
    (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · exact Or.inl ⟨hx, hy⟩
    · have hyB := (s.cover y).resolve_left hy
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hyB⟩
      · exact (s.noCross hx hxB hyB hy a).elim
  · have hxB := (s.cover x).resolve_left hx
    by_cases hyB : y ∈ B
    · exact Or.inr ⟨hxB, hyB⟩
    · exact (s.noCross ((s.cover y).resolve_right hyB) hyB hxB hx a.symm).elim

/-- Gluing preserves each colouring on its induced subgraph. -/
theorem glue_of_agreement {G : SimpleGraph V} {A B : Set V}
    (s : CoverSplit G A B) {cA : A → C} {cB : B → C}
    (hA : Proper (G.induce A) cA) (hB : Proper (G.induce B) cB)
    (agree : ∀ x : ↥(A ∩ B), cA (leftBoundary x) = cB (rightBoundary x)) :
    ∃ c : V → C, Proper G c ∧ (∀ x : A, c x = cA x) ∧ (∀ x : B, c x = cB x) := by
  classical
  let c (x : V) := if hx : x ∈ A then cA ⟨x, hx⟩ else cB ⟨x, (s.cover x).resolve_left hx⟩
  have left (x : A) : c x = cA x := by
    simp [c, x.property]
  have right (x : B) : c x = cB x := by
    by_cases hx : (x : V) ∈ A
    · exact (left ⟨x, hx⟩).trans (agree ⟨x, hx, x.property⟩)
    · simp [c, hx]
  refine ⟨c, ?_, left, right⟩
  intro x y a
  rcases s.edge_in_piece a with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [left ⟨x, hx⟩, left ⟨y, hy⟩]
    exact hA a
  · rw [right ⟨x, hx⟩, right ⟨y, hy⟩]
    exact hB a

/-- Global colouring is equivalent to a single jointly extendible boundary assignment. -/
theorem colorable_iff_shared_extension (G : SimpleGraph V) (A B : Set V)
    (s : CoverSplit G A B) :
    (∃ c : V → C, Proper G c) ↔
      ∃ β : ↥(A ∩ B) → C,
        Ext (G.induce A) leftBoundary β ∧ Ext (G.induce B) rightBoundary β := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c x, ⟨fun x => c x, by intro x y a; exact hc a, fun _ => rfl⟩,
      ⟨fun x => c x, by intro x y a; exact hc a, fun _ => rfl⟩⟩
  · rintro ⟨β, ⟨cA, hA, aA⟩, ⟨cB, hB, aB⟩⟩
    obtain ⟨c, hc, _, _⟩ := glue_of_agreement s hA hB (fun x => (aA x).trans (aB x).symm)
    exact ⟨c, hc⟩

/-- Matching patterns suffice because one piece can be recoloured by a global permutation. -/
theorem colorable_iff_matching_extensions [Finite C] (G : SimpleGraph V) (A B : Set V)
    (s : CoverSplit G A B) :
    (∃ c : V → C, Proper G c) ↔
      ∃ β γ : ↥(A ∩ B) → C,
        Ext (G.induce A) leftBoundary β ∧ Ext (G.induce B) rightBoundary γ ∧ SamePattern β γ := by
  rw [colorable_iff_shared_extension G A B s]
  constructor
  · rintro ⟨β, hA, hB⟩
    exact ⟨β, β, hA, hB, fun _ _ => Iff.rfl⟩
  · rintro ⟨β, γ, hA, hB, hp⟩
    exact ⟨γ, (ext_iff_samePattern (G.induce A) leftBoundary hp).mp hA, hB⟩

end FourColorInsight

