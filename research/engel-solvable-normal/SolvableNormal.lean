import Target
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

open scoped commutatorElement

namespace EngelSolvableNormal

variable {G : Type*} [Group G]

private def delta (a x : G) : G := x⁻¹ * a⁻¹ * x * a

private def flip (a x : G) : G := a * x⁻¹ * a⁻¹

private theorem delta_inverse (a x : G) : delta a⁻¹ x = flip a (delta a x) := by
  simp only [delta, flip, inv_inv]
  group

private theorem advance (x a : G) (m n : ℕ) :
    engelWord (engelWord x a m) a n = engelWord x a (m + n) := by
  induction n with
  | zero => simp [engelWord]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [engelWord, ih]
    rfl

private theorem delta_mem (N : Subgroup G) [N.Normal] (a : G) {x : G} (hx : x ∈ N) :
    delta a x ∈ N := by
  have conjugate := Subgroup.Normal.conj_mem ‹N.Normal› x hx a⁻¹
  simpa [delta, mul_assoc] using N.mul_mem (N.inv_mem hx) conjugate

private theorem iterate_mem (N : Subgroup G) [N.Normal] (a : G) {x : G} (hx : x ∈ N)
    (n : ℕ) : engelWord x a n ∈ N := by
  induction n with
  | zero => exact hx
  | succ n ih => exact delta_mem N a (x := engelWord x a n) ih

private theorem inverse_delta_flip (N : Subgroup G) [N.Normal]
    (comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (a : G) {x : G} (hx : x ∈ N) :
    delta a⁻¹ (flip a x) = flip a (delta a⁻¹ x) := by
  have hconj := Subgroup.Normal.conj_mem ‹N.Normal› x hx a
  have hswap : (a * x * a⁻¹)⁻¹ * x = x * (a * x * a⁻¹)⁻¹ :=
    (comm _ (N.inv_mem hconj) x hx).eq
  simp only [delta, flip, inv_inv]
  calc
    (a * x⁻¹ * a⁻¹)⁻¹ * a * (a * x⁻¹ * a⁻¹) * a⁻¹ =
        a * (x * (a * x * a⁻¹)⁻¹) * a⁻¹ := by group
    _ = a * ((a * x * a⁻¹)⁻¹ * x) * a⁻¹ := by rw [hswap]
    _ = a * (x⁻¹ * a * x * a⁻¹)⁻¹ * a⁻¹ := by group

private theorem inverse_iterate_flip (N : Subgroup G) [N.Normal]
    (comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (a : G) {x : G} (hx : x ∈ N) (n : ℕ) :
    engelWord (flip a x) a⁻¹ n = flip a (engelWord x a⁻¹ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change delta a⁻¹ (engelWord (flip a x) a⁻¹ n) = flip a (delta a⁻¹ (engelWord x a⁻¹ n))
    rw [ih, inverse_delta_flip N comm a (iterate_mem N a⁻¹ hx n)]

private theorem inverse_stops_at (N : Subgroup G) [N.Normal]
    (comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (a : G) (n : ℕ) {x : G} (hx : x ∈ N)
    (stops : engelWord x a n = 1) : engelWord x a⁻¹ n = 1 := by
  induction n generalizing x with
  | zero => exact stops
  | succ n ih =>
    have forwards : engelWord (delta a x) a n = 1 := by
      change engelWord (engelWord x a 1) a n = 1
      rw [advance, Nat.add_comm 1 n]
      exact stops
    have inN := delta_mem N a hx
    have backwards := ih inN forwards
    rw [← Nat.add_comm 1 n, ← advance x a⁻¹ 1 n]
    change engelWord (delta a⁻¹ x) a⁻¹ n = 1
    rw [delta_inverse, inverse_iterate_flip N comm a inN n, backwards]
    simp [flip]

private theorem map_iterates {Q : Type*} [Group Q] (f : G →* Q) (x a : G) (n : ℕ) :
    f (engelWord x a n) = engelWord (f x) (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelWord, map_mul, map_inv, ih]

private def series (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | n + 1 => ⁅series N n, series N n⁆

private instance seriesNormal (N : Subgroup G) [N.Normal] (n : ℕ) : (series N n).Normal := by
  induction n with
  | zero => exact ‹N.Normal›
  | succ n ih => exact Subgroup.commutator_normal (series N n) (series N n)

private theorem series_map (N : Subgroup G) (n : ℕ) :
    (derivedSeries N n).map N.subtype = series N n := by
  induction n with
  | zero =>
    change Subgroup.map N.subtype ⊤ = N
    ext x
    simp [Subgroup.mem_map]
  | succ n ih => simp only [derivedSeries_succ, Subgroup.map_commutator, ih, series]

private theorem reaches_next (N : Subgroup G) [N.Normal] {a : G} (ha : leftEngelElement a)
    (n : ℕ) {x : G} (hx : x ∈ series N n) :
    ∃ k, engelWord x a⁻¹ k ∈ series N (n + 1) := by
  let D := series N n
  let E := series N (n + 1)
  let q : G →* G ⧸ E := QuotientGroup.mk' E
  let A := D.map q
  have : A.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective E)
  have abelian : ∀ u ∈ A, ∀ v ∈ A, Commute u v := by
    rintro u ⟨y, hy, rfl⟩ v ⟨z, hz, rfl⟩
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator hy hz)
  obtain ⟨k, hk⟩ := ha x
  refine ⟨k, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change q (engelWord x a⁻¹ k) = 1
  rw [map_iterates, map_inv]
  apply inverse_stops_at A abelian (q a) k (Subgroup.mem_map_of_mem q hx)
  rw [← map_iterates, hk, map_one]

private theorem reaches_series (N : Subgroup G) [N.Normal] {a x : G}
    (ha : leftEngelElement a) (hx : x ∈ N) (n : ℕ) :
    ∃ k, engelWord x a⁻¹ k ∈ series N n := by
  induction n with
  | zero => exact ⟨0, hx⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := reaches_next N ha n hk
    exact ⟨k + l, (advance x a⁻¹ k l) ▸ hl⟩

/-- A left Engel element has a terminating inverse sequence from each member of
a solvable normal subgroup. -/
theorem inverse_stops_inside (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    {a x : G} (ha : leftEngelElement a) (hx : x ∈ N) :
    ∃ n, engelWord x a⁻¹ n = 1 := by
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := N)
  obtain ⟨k, hk⟩ := reaches_series N ha hx d
  rw [← series_map, hd, Subgroup.map_bot, Subgroup.mem_bot] at hk
  exact ⟨k, hk⟩

/-- A witness against inverse left Engel behavior has first commutator outside
every solvable normal subgroup. -/
theorem inverse_stops_of_first_commutator (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    {a x : G} (ha : leftEngelElement a) (hx : engelWord x a 1 ∈ N) :
    ∃ n, engelWord x a⁻¹ n = 1 := by
  have hinverse : engelWord x a⁻¹ 1 ∈ N := by
    change delta a⁻¹ x ∈ N
    rw [delta_inverse]
    exact Subgroup.Normal.conj_mem ‹N.Normal› _ (N.inv_mem hx) a
  obtain ⟨k, hk⟩ := inverse_stops_inside N ha hinverse
  exact ⟨1 + k, (advance x a⁻¹ 1 k) ▸ hk⟩

end EngelSolvableNormal

#print axioms EngelSolvableNormal.inverse_stops_of_first_commutator
