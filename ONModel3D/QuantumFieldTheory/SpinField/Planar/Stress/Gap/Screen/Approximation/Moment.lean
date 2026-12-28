module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal

/-! # Moment bounds for annular windows in both spin laws -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

open Critical (slidingConstant slidingConstant_pos)

variable {ρ : ProbabilityMeasure (SpinConfiguration 2)} {d : ℕ}

def varianceCost (C : ℝ) := 27 * 18^3 * C^2 * (36^2 * slidingConstant)

theorem varianceCost_nonneg (C : ℝ) : 0 ≤ varianceCost C := by
  have := slidingConstant_pos
  unfold varianceCost
  positivity

theorem variance_le (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 < C)
    {w : Site → ℝ} (hw : ∀ x, |w x| ≤ C / Report.unit ν r) :
    Signal.variance ν (box (18*r)) w ≤ varianceCost C := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs : ∀ x ∈ box (18*r), x - 0 ∈ box (18*r) := fun _ h => by rwa [sub_zero]
  have hl : (1 : ℝ) ≤ ((18*r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 18*r by omega)
  have hc := Signal.translated_card_le (s := box (18*r)) (x₀ := 0) hl
    (by simpa only [Nat.floor_natCast] using hs)
  have hx := Threshold.boxSum_pos hν r
  have hy := Threshold.boxSum_pos hν (2*(18*r))
  have hu := Report.unit_pos hν hr
  have hm : boxSum ν (2*(18*r)) ≤ 36^2 * slidingConstant * boxSum ν r := by
    have hn : 0 < ((2*(18*r) : ℕ) : ℝ) := by positivity
    refine ((div_le_iff₀ (sq_pos_of_pos hn)).mp
      (Threshold.boxSum_scale hν hr (by omega))).trans_eq ?_
    push_cast
    field_simp
    ring
  refine (Signal.variance_le_card hν (Signal.translated_sub_mem hs) (by positivity)
    (fun x _ => hw x)).trans ?_
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow, Report.unit, Real.sq_sqrt (by positivity)]
  push_cast
  unfold varianceCost
  field_simp


def momentCost (d : ℕ) (C : ℝ) : ℝ := d.factorial * varianceCost C ^ d

theorem momentCost_nonneg (d : ℕ) (C : ℝ) : 0 ≤ momentCost d C :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (varianceCost_nonneg _) _)

theorem field_moment (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 < C)
    (hρ : ρ = ν ∨ ρ = freeCube (64*r)) {P : Monomial r} (hp : P.Bound ν d C)
    (i : Fin P.degree) :
    (∫ σ, Signal.field (box (18*r)) (P.weight i) (P.color i) σ ^ (2*d) ∂ρ.toMeasure) ≤
      momentCost d C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Signal.variance_nonneg hν _ _) (variance_le hν hr hC (hp.weight i)) d)
      (Nat.cast_nonneg d.factorial))
  rcases hρ with rfl | rfl
  · exact Signal.integral_even_le hν _ _ _ _
  · exact Signal.integral_even_volume_le hν
      (Critical.Cut.box_subset (show 18*r ≤ 4*(64*r) by omega)) _ _ _

theorem product_square {k : ℕ} (hd : k ≤ d) (a : Fin k → ℝ) :
    |∏ i, a i|^2 ≤ 1 + ∑ i, a i^(2*d) := by
  rw [sq_abs, ← Finset.prod_pow]
  have hp (i : Fin k) : 0 ≤ a i^(2*d) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  by_cases h : ∀ i, a i ^ 2 ≤ 1
  · exact (Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun i _ => h i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i))
  · push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,hi,hu⟩ := Finset.exists_max_image Finset.univ
      (fun i => a i ^ 2) ⟨j, Finset.mem_univ j⟩
    have hm : 1 ≤ a i ^ 2 := hj.le.trans (hu j (Finset.mem_univ j))
    refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hu).trans ?_
    rw [Fin.prod_const]
    refine (pow_le_pow_right₀ hm hd).trans ?_
    rw [← pow_mul]
    exact (Finset.single_le_sum (fun i _ => hp i) hi).trans (le_add_of_nonneg_left zero_le_one)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
