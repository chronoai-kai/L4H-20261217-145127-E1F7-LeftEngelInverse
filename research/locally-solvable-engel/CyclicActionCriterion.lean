import Mathlib
import Target

namespace LeftEngelInverse

variable {A : Type} [Group A]

/-- Iteration of the displacement map of an automorphism. -/
def displacement (β : MulAut A) (s : A) : ℕ → A
  | 0 => s
  | n + 1 => (displacement β s n)⁻¹ * β (displacement β s n)

private def cyclicAction (β : MulAut A) : Multiplicative ℤ →* MulAut A where
  toFun k := β ^ (-k.toAdd)
  map_one' := by change β ^ (-(0 : ℤ)) = 1; simp
  map_mul' k l := by
    change β ^ (-(k.toAdd + l.toAdd)) = β ^ (-k.toAdd) * β ^ (-l.toAdd)
    rw [neg_add, zpow_add]

private theorem engelWord_one {G : Type} [Group G] (t : G) (n : ℕ) :
    engelWord 1 t n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelWord, ih]

private theorem engelWord_mul_of_commute {G : Type} [Group G] {p t : G}
    (h : Commute p t) (x : G) (n : ℕ) :
    engelWord (p * x) t (n + 1) = engelWord x t (n + 1) := by
  induction n with
  | zero =>
      have commuteInverse : p⁻¹ * t⁻¹ * p = t⁻¹ := by
        calc
          _ = p⁻¹ * (t⁻¹ * p) := by group
          _ = p⁻¹ * (p * t⁻¹) := by rw [← h.inv_right.eq]
          _ = t⁻¹ := by simp
      change (p * x)⁻¹ * t⁻¹ * (p * x) * t = x⁻¹ * t⁻¹ * x * t
      calc
        _ = x⁻¹ * (p⁻¹ * t⁻¹ * p) * x * t := by group
        _ = _ := by rw [commuteInverse]
  | succ n ih =>
      change
        (engelWord (p * x) t (n + 1))⁻¹ * t⁻¹ * engelWord (p * x) t (n + 1) * t =
          (engelWord x t (n + 1))⁻¹ * t⁻¹ * engelWord x t (n + 1) * t
      rw [ih]

private theorem engelWord_inl (φ : Multiplicative ℤ →* MulAut A) (k : Multiplicative ℤ)
    (s : A) (n : ℕ) :
    engelWord (SemidirectProduct.inl (φ := φ) s) (SemidirectProduct.inr k) n =
      SemidirectProduct.inl (displacement (φ k⁻¹) s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [engelWord, ih, displacement]
      let i : A →* SemidirectProduct A (Multiplicative ℤ) φ := SemidirectProduct.inl
      let j : Multiplicative ℤ →* SemidirectProduct A (Multiplicative ℤ) φ :=
        SemidirectProduct.inr
      let u := displacement (φ k⁻¹) s n
      change (i u)⁻¹ * (j k)⁻¹ * i u * j k = i (u⁻¹ * φ k⁻¹ u)
      have hc : (j k)⁻¹ * i u * j k = i (φ k⁻¹ u) := by
        simpa only [map_inv, inv_inv] using (SemidirectProduct.inl_aut (φ := φ) k⁻¹ u).symm
      rw [show (i u)⁻¹ * (j k)⁻¹ * i u * j k =
        (i u)⁻¹ * ((j k)⁻¹ * i u * j k) by group, hc]
      simp only [map_mul, map_inv]

theorem cyclic_action_suffices (β : MulAut A)
    (forward : ∀ s : A, ∃ n : ℕ, displacement β s n = 1)
    (backward : ∃ s : A, ∀ n : ℕ, displacement β⁻¹ s n ≠ 1) :
    wishpool_target_prop := by
  let φ := cyclicAction β
  let E := SemidirectProduct A (Multiplicative ℤ) φ
  let i : A →* E := SemidirectProduct.inl
  let j : Multiplicative ℤ →* E := SemidirectProduct.inr
  let generator : Multiplicative ℤ := Multiplicative.ofAdd 1
  let t := j generator
  have hβ : φ generator⁻¹ = β := by
    change β ^ (1 : ℤ) = β
    simp
  have hβInverse : φ generator = β⁻¹ := by
    change β ^ (-1 : ℤ) = β⁻¹
    simp
  refine ⟨E, inferInstance, t, ?_, ?_⟩
  · intro x
    let s := (φ x.right)⁻¹ x.left
    have hrepr : x = j x.right * i s := by
      ext
      · change x.left = 1 * φ x.right ((φ x.right)⁻¹ x.left)
        simp
      · change x.right = x.right * 1
        simp
    have hcomm : Commute (j x.right) t := (Commute.all x.right generator).map j
    obtain ⟨n, hn⟩ := forward s
    have first : engelWord (i s) t n = 1 := by
      simpa only [hβ, hn, map_one] using engelWord_inl φ generator s n
    refine ⟨n + 1, ?_⟩
    rw [hrepr, engelWord_mul_of_commute hcomm]
    simpa only [engelWord, first] using engelWord_one t 1
  · intro hReverse
    obtain ⟨s, hs⟩ := backward
    obtain ⟨n, hn⟩ := hReverse (i s)
    have hreplay := engelWord_inl φ generator⁻¹ s n
    rw [inv_inv, hβInverse] at hreplay
    have hOne : i (displacement β⁻¹ s n) = i 1 := by
      rw [map_one, ← hreplay]
      simpa only [map_inv] using hn
    exact hs n (SemidirectProduct.inl_injective hOne)

private theorem engelWord_eq_displacement (s a : A) (n : ℕ) :
    engelWord s a n = displacement (MulAut.conj a⁻¹) s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelWord, displacement, ih, MulAut.conj_apply, inv_inv, mul_assoc]

theorem cyclic_action_criterion :
    wishpool_target_prop ↔
      ∃ (A : Type) (_ : Group A) (β : MulAut A),
        (∀ s : A, ∃ n : ℕ, displacement β s n = 1) ∧
          (∃ s : A, ∀ n : ℕ, displacement β⁻¹ s n ≠ 1) := by
  constructor
  · rintro ⟨A, groupA, a, hForward, hBackward⟩
    refine ⟨A, groupA, MulAut.conj a⁻¹, ?_, ?_⟩
    · intro s
      obtain ⟨n, hn⟩ := hForward s
      exact ⟨n, engelWord_eq_displacement s a n ▸ hn⟩
    · change ¬∀ s : A, ∃ n : ℕ, engelWord s a⁻¹ n = 1 at hBackward
      push Not at hBackward
      obtain ⟨s, hs⟩ := hBackward
      refine ⟨s, fun n => ?_⟩
      simpa only [engelWord_eq_displacement, inv_inv, ← map_inv] using hs n
  · rintro ⟨A, groupA, β, hForward, hBackward⟩
    exact cyclic_action_suffices β hForward hBackward

end LeftEngelInverse

#print axioms LeftEngelInverse.cyclic_action_suffices

#print axioms LeftEngelInverse.cyclic_action_criterion
