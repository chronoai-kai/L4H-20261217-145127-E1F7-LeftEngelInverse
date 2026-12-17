import Mathlib.Algebra.Group.Defs

def engelWord {G : Type*} [Group G] (x a : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelWord x a n)⁻¹ * a⁻¹ * engelWord x a n * a

def leftEngelElement {G : Type*} [Group G] (a : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelWord x a n = 1

def wishpool_target_prop : Prop :=
  ∃ (G : Type) (_ : Group G) (a : G),
    leftEngelElement a ∧ ¬ leftEngelElement a⁻¹