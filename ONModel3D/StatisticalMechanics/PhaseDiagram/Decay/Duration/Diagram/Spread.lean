module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Root
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset

/-! In the root square sum, the terms of order `n³` cancel in each pair of distinct
marks. This leaves the costs of the diagonal and of the insertion errors separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Polynomial

variable {ι : Type} [DecidableEq ι]

theorem sum_pairs_insert {s : Finset ι} {u : ι} (hu : u ∉ s) (F : Finset ι → ℝ) :
    (∑ t ∈ (insert u s).powersetCard 2, F t) =
      (∑ t ∈ s.powersetCard 2, F t) + ∑ v ∈ s, F {u, v} := by
  rw [powersetCard_succ_insert hu 1, sum_union]
  · refine congrArg _ ?_
    rw [sum_image, powersetCard_one, sum_map]
    · rfl
    · intro S hS T hT he
      have h1 : u ∉ S := fun h => hu ((mem_powersetCard.mp hS).1 h)
      have h2 : u ∉ T := fun h => hu ((mem_powersetCard.mp hT).1 h)
      rw [← erase_insert h1, he, erase_insert h2]
  · refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp ht'
    exact hu ((mem_powersetCard.mp ht).1 (mem_insert_self u T))

theorem square_sum (s : Finset ι) (F : ι → ℝ) :
    (∑ u ∈ s, F u) ^ 2 =
      (∑ u ∈ s, F u ^ 2) + 2 * ∑ t ∈ s.powersetCard 2, ∏ u ∈ t, F u := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp ht
      rw [subset_empty.mp h1, card_empty] at h2
      omega
    simp [he]
  | @insert u s hu ih =>
    rw [sum_insert hu, sum_insert hu, sum_pairs_insert hu, add_sq, ih]
    have h1 (v) (hv : v ∈ s) : ∏ a ∈ ({u, v} : Finset ι), F a = F u * F v :=
      prod_pair (show u ≠ v from fun he => hu (he ▸ hv))
    rw [sum_congr rfl h1, ← mul_sum]
    ring

/-- The first coefficients before taking the limit. -/
structure Initial (p : ℝ[X]) (s : Finset ι) (U : Finset ι → ℝ) : Prop where
  zero : p.coeff 0 = U ∅
  one : p.coeff 1 = -(∑ u ∈ s, U {u})
  two : p.coeff 2 = ∑ t ∈ s.powersetCard 2, U t

theorem Initial.expand {p : ℝ[X]} {s : Finset ι} {U : Finset ι → ℝ}
    (h : Initial p s U) (h0 : U ∅ ≠ 0) :
    spread p =
      ((∑ u ∈ s, U {u} ^ 2) + 2 * ∑ t ∈ s.powersetCard 2,
        ((∏ u ∈ t, U {u}) - U t * U ∅)) / U ∅ ^ 2 := by
  rw [spread, h.zero, h.one, h.two, div_pow, neg_sq, square_sum, sum_sub_distrib, ← sum_mul]
  field_simp
  ring

theorem Initial.cap {p : ℝ[X]} {s : Finset ι} {U : Finset ι → ℝ}
    (h : Initial p s U) (h0 : U ∅ ≠ 0) {A B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ u ∈ s, U {u} ^ 2 ≤ A * s.card * U ∅ ^ 2)
    (h2 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      U {u} * U {v} - U {u, v} * U ∅ ≤ B * U ∅ ^ 2) :
    spread p ≤ (A + 2 * B) * (s.card : ℝ) ^ 2 := by
  have h3 : ((s.powersetCard 2).card : ℝ) ≤ (s.card : ℝ) ^ 2 := by
    rw [card_powersetCard, ← Nat.cast_pow]
    refine Nat.cast_le.mpr ?_
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h4 (t) (ht : t ∈ s.powersetCard 2) :
      (∏ u ∈ t, U {u}) - U t * U ∅ ≤ B * U ∅ ^ 2 := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hc
    rw [prod_pair huv]
    exact h2 _ (hs (mem_insert_self u _)) _ (hs (mem_insert_of_mem (mem_singleton_self v))) huv
  rw [h.expand h0, div_le_iff₀ (sq_pos_of_ne_zero h0)]
  have ha := sum_le_card_nsmul _ _ _ h1
  have hb := sum_le_card_nsmul _ _ _ h4
  rw [nsmul_eq_mul] at ha hb
  exact (add_le_add ha (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right h3 (by positivity))) zero_le_two)).trans_eq (by ring)

theorem Initial.top {p : ℝ[X]} {s : Finset ι} {U : Finset ι → ℝ}
    (h : Initial p s U) (hs : 1 ≤ s.card) (hd : p.natDegree ≤ s.card)
    (hst : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) (h0 : U ∅ ≠ 0)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : |U ∅| ≤ (C * √s.card) ^ s.card)
    (h1 : ∀ u ∈ s, U {u} ^ 2 ≤ A * s.card * U ∅ ^ 2)
    (h2 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      U {u} * U {v} - U {u, v} * U ∅ ≤ B * U ∅ ^ 2) :
    |p.coeff s.card| ≤ (C * √(A + 2 * B)) ^ s.card * (s.card : ℝ) ^ s.card := by
  have h3 : spread p ≤ s.card * (√(A + 2 * B) * √s.card) ^ 2 := by
    refine (h.cap h0 hB h1 h2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have h4 := coeff_cap (by positivity) (h.zero.trans_ne h0) hs hd hst h3
  rw [h.zero] at h4
  refine (h4.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
  rw [← mul_pow, ← mul_pow, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
