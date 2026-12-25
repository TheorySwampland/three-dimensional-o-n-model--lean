module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Corner
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.LinearCombination

/-! The exchange with constant one for a homogeneous multiaffine function and fixed
weights, reconnect/exchange.md (1). The quotient of the two parts in one variable is
compared at a large and at a small value of the remaining variables of the first set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset Filter
open scoped Topology

variable {L : Type} [DecidableEq L] [Fintype L] {f : Finset L → ℝ} {a : L} {A : Finset L} {k : ℕ}
  {ξ : L → ℝ}

omit [Fintype L] in
theorem point_pos (hξ : ∀ l, 0 < ξ l) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (l : L) :
    0 < point A ξ p q l := by
  unfold point
  split
  · exact hp
  · exact mul_pos hq (hξ l)

theorem inv_pow_cancel {u : ℝ} (hu : 0 < u) (n : ℕ) : (u⁻¹) ^ n * u ^ n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ hu.ne', one_pow]

theorem slice_far_one (hd : ∀ S, f S ≠ 0 → S.card = k) {u : ℝ} (hu : 0 < u) :
    slice f (univ.erase a) {a} (point A ξ u⁻¹ 1) = (u⁻¹) ^ (k-1) *
      ∑ S ∈ (univ.erase a).powerset, f (S ∪ {a}) * (u ^ (S \ A).card * ∏ l ∈ S \ A, ξ l) := by
  rw [slice, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases h : f (S ∪ {a}) = 0
  · rw [h]; ring
  have h1 := card_insert_part hd (mem_rest.mp hS) h
  have h2 := card_split S A
  rw [prod_point, one_pow, one_mul,
    show k - 1 = (S ∩ A).card + (S \ A).card by omega, pow_add]
  linear_combination (-(f (S ∪ {a}) * u⁻¹ ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l)) *
    inv_pow_cancel hu (S \ A).card

theorem slice_far_zero (hd : ∀ S, f S ≠ 0 → S.card = k) (hA : A.card = k) (ha : a ∈ A)
    {u : ℝ} (hu : 0 < u) :
    slice f (univ.erase a) ∅ (point A ξ u⁻¹ 1) = (u⁻¹) ^ (k-1) *
      ∑ S ∈ (univ.erase a).powerset,
        f (S ∪ ∅) * (u ^ ((S \ A).card - 1) * ∏ l ∈ S \ A, ξ l) := by
  rw [slice, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases h : f (S ∪ ∅) = 0
  · rw [h]; ring
  have h1 := hd _ h
  rw [union_empty] at h1
  have h2 := card_split S A
  have h3 := inter_lt hA ha (mem_rest.mp hS)
  rw [prod_point, one_pow, one_mul,
    show k - 1 = (S ∩ A).card + ((S \ A).card - 1) by omega, pow_add]
  linear_combination (-(f (S ∪ ∅) * u⁻¹ ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l)) *
    inv_pow_cancel hu ((S \ A).card - 1)

theorem exchange_scale (hf : Rayleigh f) (h0 : 0 ≤ f) (hd : ∀ S, f S ≠ 0 → S.card = k)
    (hA : A.card = k) (ha : a ∈ A) (hξ : ∀ l, 0 < ξ l) (hp : 0 < f Aᶜ) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) :
    (∑ S ∈ (univ.erase a).powerset, f (S ∪ {a}) * (u ^ (S \ A).card * ∏ l ∈ S \ A, ξ l)) *
        ∑ S ∈ (univ.erase a).powerset, f (S ∪ ∅) * (u ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l) ≤
      (∑ S ∈ (univ.erase a).powerset, f (S ∪ {a}) * (u ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l)) *
        ∑ S ∈ (univ.erase a).powerset,
          f (S ∪ ∅) * (u ^ ((S \ A).card - 1) * ∏ l ∈ S \ A, ξ l) := by
  have hm := hf.mono h0 (point_pos (A := A) hξ hu one_pos) (y := point A ξ u⁻¹ 1) (a := a)
    (S := Aᶜ) (fun l => by
      unfold point
      split
      · exact hu1.trans ((one_le_inv₀ hu).mpr hu1)
      · exact le_rfl) (by simpa using ha) hp
  have hn (T : Finset L) : slice f (univ.erase a) T (point A ξ u 1) =
      ∑ S ∈ (univ.erase a).powerset, f (S ∪ T) * (u ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l) :=
    sum_congr rfl fun S _ => by rw [prod_point, one_pow, one_mul]
  rw [slice_far_one hd hu, slice_far_zero hd hA ha hu, hn, hn] at hm
  exact le_of_mul_le_mul_left (by linarith only [hm]) (pow_pos (inv_pos.mpr hu) (k-1))

omit [DecidableEq L] [Fintype L] in
theorem tendsto_corner (P : Finset (Finset L)) (g h : Finset L → ℝ) (e : Finset L → ℕ) :
    Tendsto (fun u : ℝ => ∑ S ∈ P, g S * (u ^ e S * h S)) (𝓝[>] 0)
      (𝓝 (∑ S ∈ P, g S * (0 ^ e S * h S))) :=
  ((show Continuous fun u : ℝ => ∑ S ∈ P, g S * (u ^ e S * h S) by fun_prop).tendsto 0).mono_left
    nhdsWithin_le_nhds

theorem exchange_weight (hf : Rayleigh f) (h0 : 0 ≤ f) (hd : ∀ S, f S ≠ 0 → S.card = k)
    (hA : A.card = k) (hB : Aᶜ.card = k) (ha : a ∈ A) (hξ : ∀ l, 0 < ξ l) (hp : 0 < f Aᶜ) :
    f A * (f Aᶜ * ∏ l ∈ Aᶜ, ξ l) ≤
      (∑ b ∈ Aᶜ, f (insert a (Aᶜ.erase b)) * ∏ l ∈ Aᶜ.erase b, ξ l) *
        ∑ b ∈ Aᶜ, f (insert b (A.erase a)) * ξ b := by
  have hl := le_of_tendsto_of_tendsto
    ((tendsto_corner _ _ _ _).mul (tendsto_corner _ _ _ _))
    ((tendsto_corner _ _ _ _).mul (tendsto_corner _ _ _ _)) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds one_pos)]
        with u hu hu1 using exchange_scale hf h0 hd hA ha hξ hp hu hu1)
  rwa [corner_full hd hA ha, corner_empty hd hB ha, corner_remove hd hB ha,
    corner_insert hd hA ha] at hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
