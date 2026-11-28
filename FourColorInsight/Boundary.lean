import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace FourColorInsight

/-- Properness for a function into any palette. -/
def Proper {V C : Type*} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

/-- A colouring of a labelled boundary extends to a proper colouring of the graph. -/
def Ext {V I C : Type*} (G : SimpleGraph V) (boundary : I → V) (β : I → C) : Prop :=
  ∃ c : V → C, Proper G c ∧ ∀ i, c (boundary i) = β i

/-- The colours themselves are forgotten, while equality at each pair of labels is retained. -/
def SamePattern {I C : Type*} (β γ : I → C) : Prop :=
  ∀ i j, β i = β j ↔ γ i = γ j

end FourColorInsight
