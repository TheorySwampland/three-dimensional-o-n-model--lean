module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Sum
import Mathlib.Tactic.FieldSimp

/-! In the half of the cube closest to a face, sum the transverse
factor separately on each layer. In the other half the depth factor
can be bounded uniformly before summing the entire transverse term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian Threshold Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {R l k : ℕ} {y : Site}

local notation "A" => Lower.axialFactor * prefixMaximum ν R

private theorem depth_le (e : Side) (hy : y ∈ box R) : depth R e y ≤ 2 * R + 1 := by
  have h := (box_mem_iff y R).mp hy e.1
  simp only [depth, level, Pi.zero_apply, zero_add]
  split <;> omega

private theorem depth_card (hR : 0 < R) (e : Side) (k : ℕ) :
    (((box R).filter fun y => depth R e y = k).card : ℝ) ≤ (3 * (R : ℝ)) ^ 2 := by
  have hs : ((box R).filter fun y => depth R e y = k) ⊆
      ((box R).filter fun y => layer R e y = k - 1) := by
    intro y hy
    obtain ⟨hy, hk⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, congrArg (· - 1) hk⟩
  have hb := (Finset.card_le_card hs).trans (layer_card R e (k - 1))
  exact_mod_cast hb.trans (Nat.pow_le_pow_left (by omega : 2 * R + 1 ≤ 3 * R) 2)

private theorem far_transverse (e : Side) (he : e.1 ≠ 0) (hy : y ∈ box R)
    (hk : 2 * depth R e y ≤ R) : R ≤ 4 * transverse y := by
  have ht (i : Fin 3) (hi : i ≠ 0) : (y i).natAbs ≤ transverse y := by
    unfold transverse
    fin_cases i
    · exact (hi rfl).elim
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h := ht e.1 he
  have hb := (box_mem_iff y R).mp hy e.1
  simp only [depth, level, Pi.zero_apply, zero_add] at hk
  split at hk <;> omega

private theorem layer_transverse (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (e : Side) (l : ℕ) (hk : 2 * k ≤ R) :
    (∑ y ∈ box R with depth R e y = k, transverseTerm ν l y) ≤ 72 * A * √(R : ℝ) := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  by_cases he : e.1 = 0
  · refine (transverse_slice hν hR l (Finset.filter_subset _ _) ?_).trans ?_
    · intro x hx y hy
      obtain ⟨hx, hdx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hdy⟩ := Finset.mem_filter.mp hy
      have hh := (box_mem_iff x R).mp hx e.1
      have hh' := (box_mem_iff y R).mp hy e.1
      rw [← he]
      simp only [depth, level, Pi.zero_apply, zero_add] at hdx hdy
      cases h : e.2 <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hdx hdy <;> omega
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hA.le)
        (Real.sqrt_nonneg _)
  have hp := power_pos hR
  refine (Finset.sum_le_card_nsmul _ _ (8 * A / power R) ?_).trans ?_
  · intro y hy
    obtain ⟨hy, hdy⟩ := Finset.mem_filter.mp hy
    rw [transverseTerm]
    split
    · rw [← mul_assoc]
      exact axial_away hν hR (by omega) (by have := transverse_le hy; omega)
        (far_transverse e he hy (by rwa [hdy]))
    · positivity
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (depth_card hR e k) (by positivity)).trans_eq ?_
  have hr : (R : ℝ) ^ 2 = power R * √(R : ℝ) := by
    rw [power, mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _), sq]
  rw [mul_pow, hr]
  field_simp
  ring

private def faceTerm (ν : State) (R l : ℕ) (e : Side) (y : Site) : ℝ :=
  if l < depth R e y ∧ 2 * depth R e y ≤ R then
    axial ν (depth R e y) * transverseTerm ν l y else 0

private theorem face_sum (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hl : 1 ≤ l) (hlR : l ≤ R) (e : Side) :
    (∑ y ∈ box R, faceTerm ν R l e y) ≤ 144 * A ^ 2 * √((R : ℝ) / l) := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  have hm : ∀ y ∈ box R, depth R e y ∈ Finset.range (2 * R + 1 + 1) :=
    fun _ hy => Finset.mem_range.mpr (Nat.lt_succ_of_le (depth_le e hy))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ Finset.range (2 * R + 1 + 1),
        (if l < k then axial ν k else 0) * (72 * A * √(R : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_congr rfl (g := fun y =>
        if l < k ∧ 2 * k ≤ R then axial ν k * transverseTerm ν l y else 0)
        (fun y hy => by rw [faceTerm, (Finset.mem_filter.mp hy).2])]
      by_cases hk : l < k ∧ 2 * k ≤ R
      · simp only [ite_eq_left hk, ite_eq_left hk.1, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (layer_transverse hν hR e l hk.2) (axial_nonneg hν _)
      · simp only [ite_eq_right hk, Finset.sum_const_zero]
        exact mul_nonneg (ite_nonneg (axial_nonneg hν _) le_rfl) (by positivity)
    _ ≤ (2 * A / √(l : ℝ)) * (72 * A * √(R : ℝ)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (axial_tail hν hR hl (by omega) (by omega)) (by positivity)
    _ = _ := by rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring

private theorem split_point (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (l : ℕ) (e : Side) (hy : y ∈ box R) :
    (if l < depth R e y ∧ l < transverse y then
      axial ν (depth R e y) * axial ν (transverse y) else 0) ≤
      faceTerm ν R l e y + (8 * A / power R) * transverseTerm ν l y := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  have hp := power_pos hR
  have hterm := transverseTerm_nonneg hν l y
  have hfar : 0 ≤ (8 * A / power R) * transverseTerm ν l y :=
    mul_nonneg (by positivity) hterm
  unfold faceTerm
  by_cases hy' : l < depth R e y ∧ l < transverse y
  · rw [ite_eq_left hy']
    have he : transverseTerm ν l y = axial ν (transverse y) := ite_eq_left hy'.2
    rw [← he]
    by_cases hh : 2 * depth R e y ≤ R
    · rw [ite_eq_left (And.intro hy'.1 hh)]
      exact le_add_of_nonneg_right hfar
    rw [ite_eq_right (fun h => hh h.2), zero_add, ← mul_assoc]
    have hd := depth_le e hy
    exact mul_le_mul_of_nonneg_right (axial_away hν hR (by omega) (by omega) (by omega)) hterm
  rw [ite_eq_right hy']
  exact add_nonneg (ite_nonneg (mul_nonneg (axial_nonneg hν _) hterm) le_rfl) hfar

/-- The two axial factors give the square-root ratio of the radii,
uniformly for all six faces, as in foldcharge.md (6). -/
theorem geometry (hν : IsFreeBoundaryState betaChi ν) : Geometry ν := by
  have hK := Lower.axialFactor_pos
  refine ⟨720 * Lower.axialFactor ^ 2, by positivity, fun R hR l hl hlR e => ?_⟩
  have hR' : 0 < R := by omega
  have hp := power_pos hR'
  have hA : 0 < Lower.axialFactor * prefixMaximum ν R :=
    mul_pos hK (zero_lt_one.trans_le (one_le_prefixMaximum hν hR'))
  have hs : 1 ≤ √((R : ℝ) / l) := by
    have hh : 1 ≤ (R : ℝ) / l := (one_le_div (Nat.cast_pos.mpr hl)).mpr
      (Nat.cast_le.mpr (by omega))
    exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt hh)
  refine (Finset.sum_le_sum fun y hy => split_point hν hR' l e hy).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (face_sum hν hR' hl (by omega) e)
    (mul_le_mul_of_nonneg_left (transverse_sum hν hR' l) (by positivity))).trans ?_
  have hc : (8 * (Lower.axialFactor * prefixMaximum ν R) / power R) *
      (72 * (Lower.axialFactor * prefixMaximum ν R) * power R) =
      576 * (Lower.axialFactor * prefixMaximum ν R) ^ 2 := by field_simp; ring
  rw [hc]
  exact (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
end
