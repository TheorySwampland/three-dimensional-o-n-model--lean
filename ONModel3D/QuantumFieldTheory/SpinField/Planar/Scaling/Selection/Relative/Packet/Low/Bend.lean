module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Area
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A covariance on the integers with zero sum and nonnegative
triangular energies cannot stay above a multiple of the inverse
cube. Its second moment would diverge with the wrong sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Filter Finset
open Letter.Packet.Field.Plane (weight support weight_outside)
open Letter.Packet.Field.Plane.Weight (overlap overlap_bound)
open scoped Topology

private theorem square_loss {L : ℕ} (h : 0 < L) (j : ℤ) (T : Finset ℤ) :
    ∑ m ∈ T, (weight L m - weight L (m-j))^2 ≤ 2 * (overlap L 0 - overlap L j) := by
  let S := (support L).image (fun m => m+j)
  let W := T ∪ (support L ∪ S)
  have h₁ : support L ⊆ W := subset_union_left.trans subset_union_right
  have h₂ : S ⊆ W := subset_union_right.trans subset_union_right
  have hp (k : ℤ) : (∑ m ∈ W, weight L m * weight L (m-k)) = overlap L k := by
    refine (sum_subset h₁ fun m _ hm => ?_).symm
    rw [weight_outside h hm,zero_mul]
  have hs : (∑ m ∈ W, weight L (m-j)^2) = overlap L 0 := by
    rw [← sum_subset h₂ (f := fun m => weight L (m-j)^2) ?_]
    · unfold S
      rw [sum_image (fun _ _ _ _ h' => add_right_cancel h'),overlap]
      simp [sq]
    intro m _ hm
    have hn : m-j ∉ support L := fun hn => hm (mem_image.mpr ⟨m-j,hn,sub_add_cancel _ _⟩)
    rw [weight_outside h hn,zero_pow (by decide : 2 ≠ 0)]
  have hx := hp 0
  simp only [sub_zero,← sq] at hx
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left : T ⊆ W)
    fun _ _ _ => sq_nonneg _).trans_eq ?_
  change ∑ m ∈ W, _ = _
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,hs,hp j,hx]
  ring

theorem overlap_lower {L : ℕ} (h : 0 < L) {j : ℤ} (hj : 4*|j| ≤ L) :
    (j:ℝ)^2 / (4*(L:ℝ)) ≤ overlap L 0 - overlap L j := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr h
  let T := Icc (max 1 (1+j)) (min (L:ℤ) (L+j))
  have hw {m : ℤ} (h₁ : 1 ≤ m) (h₂ : m ≤ L) : weight L m = 1 - ((m:ℝ)-1/2)/L := by
    have h₁' : (1:ℝ) ≤ m := by exact_mod_cast h₁
    have h₂' : (m:ℝ) ≤ L := by exact_mod_cast h₂
    rw [weight,abs_of_nonneg (by linarith only [h₁']),max_eq_right]
    rw [sub_nonneg,div_le_one hl]
    linarith only [h₂']
  have ht := square_loss h j T
  have he : ∀ m ∈ T, (weight L m - weight L (m-j))^2 = (j:ℝ)^2/(L:ℝ)^2 := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    rw [hw (by omega) (by omega),hw (by omega) (by omega),← div_pow]
    push_cast
    rw [show (1-((m:ℝ)-1/2)/L-(1-((m:ℝ)-j-1/2)/L)) = -((j:ℝ)/L) by ring,neg_sq]
  have hc : (L:ℝ)/2 ≤ (T.card:ℝ) := by
    have hh : (L:ℤ) ≤ 2*(T.card:ℤ) := by
      rw [Int.card_Icc]
      have := abs_le.mp (show |j| ≤ |j| from le_rfl)
      omega
    have hq : (L:ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast hh
    linarith only [hq]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at ht
  have hb := (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (j:ℝ)^2/(L:ℝ)^2 by positivity)).trans ht
  have hq : (L:ℝ)/2 * ((j:ℝ)^2/(L:ℝ)^2) = 2*((j:ℝ)^2/(4*(L:ℝ))) := by
    field_simp
    ring
  rw [hq] at hb
  exact le_of_mul_le_mul_left hb zero_lt_two

theorem bend {c : ℤ → ℝ} (hc : HasSum c 0)
    (he : ∀ L : ℕ, 0 < L →
      0 ≤ ∑ m ∈ support L, ∑ n ∈ support L, weight L m * weight L n * c (m-n))
    {a : ℝ} (ha : 0 < a) {K : ℕ} (hK : 1 ≤ K)
    (hp : ∀ j : ℤ, (K:ℤ) ≤ |j| → a / |(j:ℝ)|^3 ≤ c j) : False := by
  let J := Icc (-(K:ℤ)) K
  let B := ∑ j ∈ J, (j:ℝ)^2 * |c j|
  have hb (n : ℕ) (hn : K ≤ n) : ∑ j ∈ Ioc K n, a / (j:ℝ) ≤ 8*B := by
    let L := 4*n
    have hL : 0 < L := by omega
    have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
    let g (j : ℤ) := (overlap L 0 - overlap L j) * c j
    have ho (j : ℤ) : 0 ≤ overlap L 0 - overlap L j := by
      have h := square_loss hL j ∅
      rw [sum_empty] at h
      linarith only [h]
    have hg : HasSum g (-(∑ m ∈ support L, ∑ n ∈ support L,
        weight L m * weight L n * c (m-n))) := by
      refine ((Letter.Packet.Field.Plane.Weight.expand hc hL).neg).congr_fun fun j => ?_
      ring
    let I := (Ioc K n).map (Nat.castEmbedding : ℕ ↪ ℤ)
    have hd : Disjoint I J := by
      refine disjoint_left.mpr fun j hi hj => ?_
      obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
      have h₁ := (mem_Ioc.mp hi').1
      have h₂ := (mem_Icc.mp hj).2
      change (i:ℤ) ≤ K at h₂
      omega
    have hs := sum_le_hasSum (I ∪ J) (fun j hj => ?_) hg
    · rw [sum_union hd] at hs
      have h₁ : ∑ i ∈ Ioc K n, a/(i:ℝ)/(4*(L:ℝ)) ≤ ∑ j ∈ I, g j := by
        rw [sum_map]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
        change _ ≤ (overlap L 0 - overlap L (i:ℤ)) * c (i:ℤ)
        have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
        have h₂ := hp (i:ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg i)]; omega)
        rw [Int.cast_natCast,abs_of_pos hi₀] at h₂
        have h₃ := overlap_lower hL (j := (i:ℤ))
          (by rw [abs_of_nonneg (Int.natCast_nonneg i)]; push_cast [L]; omega)
        rw [Int.cast_natCast] at h₃
        refine le_trans (le_of_eq ?_) (mul_le_mul h₃ h₂ (by positivity) (ho _))
        field_simp
      have h₂ : -(∑ j ∈ J, g j) ≤ 2*B/(L:ℝ) := by
        rw [← sum_neg_distrib,mul_div_right_comm,mul_sum]
        refine sum_le_sum fun j _ => ?_
        have hq := overlap_bound hL j
        have hr : overlap L 0 - overlap L j ≤ 2*(j:ℝ)^2/L := by
          rw [show 4*(j:ℝ)^2/L = 2*(2*(j:ℝ)^2/L) by ring] at hq
          exact le_of_mul_le_mul_left hq zero_lt_two
        calc
          _ = (overlap L 0 - overlap L j) * (-c j) := by ring
          _ ≤ (overlap L 0 - overlap L j) * |c j| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (ho j)
          _ ≤ (2*(j:ℝ)^2/L) * |c j| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
          _ = _ := by ring
      have h₃ := he L hL
      have h₄ : (∑ i ∈ Ioc K n, a/(i:ℝ))/(4*(L:ℝ)) ≤ 2*B/(L:ℝ) := by
        rw [sum_div]
        linarith only [h₁,h₂,h₃,hs]
      rw [div_le_div_iff₀ (by positivity) hl] at h₄
      refine le_of_mul_le_mul_right (h₄.trans_eq ?_) hl
      ring
    rw [mem_union,not_or] at hj
    refine mul_nonneg (ho j) (le_trans (by positivity) (hp j ?_))
    by_contra! hn'
    exact hj.2 (mem_Icc.mpr (abs_le.mp hn'.le))
  have ht : Summable (fun j : ℕ => a/(j:ℝ)) := by
    refine summable_of_sum_range_le (c := (∑ j ∈ range (K+1), a/(j:ℝ)) + 8*B)
      (fun j => div_nonneg ha.le (Nat.cast_nonneg j)) fun n => ?_
    refine (sum_le_sum_of_subset_of_nonneg (t := range (K+1) ∪ Ioc K (max K n)) ?_
      fun j _ _ => div_nonneg ha.le (Nat.cast_nonneg j)).trans ?_
    · intro j hj
      have hj' := mem_range.mp hj
      rw [mem_union,mem_range,mem_Ioc]
      omega
    rw [sum_union (disjoint_left.mpr fun j h₁ h₂ => by
      have := mem_range.mp h₁
      have := (mem_Ioc.mp h₂).1
      omega)]
    exact add_le_add le_rfl (hb _ (le_max_left ..))
  refine Real.not_summable_natCast_inv ((ht.mul_left a⁻¹).congr fun j => ?_)
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ ha.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
