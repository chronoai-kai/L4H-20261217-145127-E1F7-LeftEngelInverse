import CyclicActionCriterion

namespace LeftEngelInverse

variable {A : Type} [Group A]

/-- Iterate the map that takes each forward displacement value to its group inverse. -/
def reverseDisplacement (β : MulAut A) (x : A) : ℕ → A
  | 0 => x
  | n + 1 => (β (reverseDisplacement β x n))⁻¹ * reverseDisplacement β x n

private theorem displacement_shift (β : MulAut A) (x : A) (n : ℕ) :
    displacement β x (n + 1) = displacement β (x⁻¹ * β x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (displacement β x (n + 1))⁻¹ * β (displacement β x (n + 1)) =
      (displacement β (x⁻¹ * β x) n)⁻¹ * β (displacement β (x⁻¹ * β x) n)
    rw [ih]

private theorem reverse_shift (β : MulAut A) (x : A) (n : ℕ) :
    reverseDisplacement β x (n + 1) = reverseDisplacement β ((β x)⁻¹ * x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (β (reverseDisplacement β x (n + 1)))⁻¹ * reverseDisplacement β x (n + 1) =
      (β (reverseDisplacement β ((β x)⁻¹ * x) n))⁻¹ * reverseDisplacement β ((β x)⁻¹ * x) n
    rw [ih]

private theorem map_reverse (β : MulAut A) (x : A) (n : ℕ) :
    β (reverseDisplacement β x n) = reverseDisplacement β (β x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reverseDisplacement, map_mul, map_inv, ih]

theorem inverse_displacement_eq_one_iff (β : MulAut A) (x : A) (n : ℕ) :
    displacement β⁻¹ x n = 1 ↔ reverseDisplacement β x n = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [displacement_shift, reverse_shift, ih]
    have relates : β (x⁻¹ * β⁻¹ x) = (β x)⁻¹ * x := by
      rw [map_mul, map_inv]
      simp
    rw [← relates, ← map_reverse, map_eq_one_iff (f := β) β.injective]

private theorem displacement_conjugacy (β γ k : MulAut A)
    (intertwine : ∀ y, β (k y) = k (γ y)) (y : A) (n : ℕ) :
    displacement β (k y) n = k (displacement γ y n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [displacement, ih, intertwine, map_mul, map_inv]

/-- The first two reverse steps lead to an orbit starting at the second forward
displacement, for an inner modification of the original automorphism. -/
theorem reverse_displacement_peel (β : MulAut A) (x : A) (n : ℕ) :
    let z := displacement β x 1
    let w := displacement β x 2
    reverseDisplacement β x (n + 2) =
      z * reverseDisplacement (MulAut.conj w * β) w n * z⁻¹ := by
  dsimp only
  let z := displacement β x 1
  let w := displacement β x 2
  let γ := MulAut.conj w * β
  change reverseDisplacement β x (n + 2) = z * reverseDisplacement γ w n * z⁻¹
  have imageZ : β z = z * w := by
    change β z = z * (z⁻¹ * β z)
    group
  have stepOne : reverseDisplacement β x 1 = z⁻¹ := by
    simp only [z, displacement, reverseDisplacement, mul_inv_rev, inv_inv]
  have intertwine (y : A) : β (z * y * z⁻¹) = z * γ y * z⁻¹ := by
    simp only [map_mul, map_inv, imageZ, γ, MulAut.mul_apply, MulAut.conj_apply]
    group
  induction n with
  | zero =>
    change (β (reverseDisplacement β x 1))⁻¹ * reverseDisplacement β x 1 = z * w * z⁻¹
    rw [stepOne, map_inv, inv_inv, imageZ]
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, reverseDisplacement, ih, intertwine,
      reverseDisplacement]
    group

theorem inverse_displacement_at_three (β : MulAut A) (x : A)
    (stops : displacement β x 3 = 1) : displacement β⁻¹ x 3 = 1 := by
  apply (inverse_displacement_eq_one_iff β x 3).2
  let z := displacement β x 1
  let w := displacement β x 2
  have fixed : β w = w := (inv_mul_eq_one.mp (show w⁻¹ * β w = 1 from stops)).symm
  have fixedInner : (MulAut.conj w * β) w = w := by
    simp [MulAut.mul_apply, MulAut.conj_apply, fixed]
  have peel := reverse_displacement_peel β x 1
  change reverseDisplacement β x 3 =
    z * reverseDisplacement (MulAut.conj w * β) w 1 * z⁻¹ at peel
  rw [peel]
  simp [reverseDisplacement, fixedInner]

theorem second_displacement_obstruction (β : MulAut A) (x : A)
    (forward : ∀ y : A, ∃ n : ℕ, displacement β y n = 1)
    (failure : ∀ n : ℕ, displacement β⁻¹ x n ≠ 1) :
    let w := displacement β x 2
    let γ := MulAut.conj w * β
    (∀ y : A, ∃ n : ℕ, displacement γ y n = 1) ∧
      (∀ n : ℕ, displacement γ⁻¹ w n ≠ 1) := by
  dsimp only
  let z := displacement β x 1
  let w := displacement β x 2
  let γ := MulAut.conj w * β
  change (∀ y : A, ∃ n : ℕ, displacement γ y n = 1) ∧
    (∀ n : ℕ, displacement γ⁻¹ w n ≠ 1)
  have imageZ : β z = z * w := by
    change β z = z * (z⁻¹ * β z)
    group
  have intertwine (y : A) : β (MulAut.conj z y) = MulAut.conj z (γ y) := by
    simp only [map_mul, map_inv, imageZ, γ, MulAut.mul_apply, MulAut.conj_apply]
    group
  constructor
  · intro y
    obtain ⟨n, stops⟩ := forward (MulAut.conj z y)
    rw [displacement_conjugacy β γ (MulAut.conj z) intertwine] at stops
    exact ⟨n, (MulAut.conj z).injective (stops.trans (map_one _).symm)⟩
  · intro n stops
    have reverseStops := (inverse_displacement_eq_one_iff γ w n).1 stops
    have peel := reverse_displacement_peel β x n
    change reverseDisplacement β x (n + 2) = z * reverseDisplacement γ w n * z⁻¹ at peel
    rw [reverseStops, mul_one, mul_inv_cancel] at peel
    exact failure (n + 2) ((inverse_displacement_eq_one_iff β x _).2 peel)

end LeftEngelInverse

#print axioms LeftEngelInverse.inverse_displacement_eq_one_iff
#print axioms LeftEngelInverse.reverse_displacement_peel
#print axioms LeftEngelInverse.inverse_displacement_at_three

#print axioms LeftEngelInverse.second_displacement_obstruction
