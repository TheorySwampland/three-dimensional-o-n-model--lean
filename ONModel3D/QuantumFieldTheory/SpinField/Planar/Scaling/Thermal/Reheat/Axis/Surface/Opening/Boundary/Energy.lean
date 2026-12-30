module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A row sum on a fixed physical board controls the quadratic
cost of a test. The constants use only the size of the board and
the ratio of the field multiplier to the variance unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary

open StatisticalMechanics.PhaseDiagram (spinTwoPoint_neg)
open MeasureTheory Critical NonGaussian Filter QFTInfra.Foundation
open Planar.Recovery (location)
open Planar.Recovery.Smooth (board)
open Planar.Recovery.Block.Smooth (fine fine_radius scale scale_pos)
open Planar.Recovery.Block.Union.Boundary (Supported reading weights mass_sum)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : Spacing} {k : ℕ} {D : ℝ}
    {f : SpinTest 2}

def cost (k : ℕ) : ℝ := slidingConstant * (↑(2*(6*scale k) : ℕ) : ℝ)^2

theorem cost_pos (k : ℕ) : 0 < cost k :=
  mul_pos slidingConstant_pos (sq_pos_of_pos (Nat.cast_pos.mpr
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (scale_pos k)))))

private theorem row (hν : NonGaussian.Mesh.Input ν) {x : Site}
    (hx : x ∈ board (fine k a)) :
    ∑ y ∈ board (fine k a), twoPoint ν (y-x) ≤ cost k * boxSum ν (meshRadius a) := by
  let r := meshRadius a
  let m := 2*(6*scale k)
  have hr : 0 < r := meshRadius_pos a
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (scale_pos k))
  have hg := hν.positive.twoPoint_nonneg
  have h := sliding_of_reflection hν.reflected hν.symmetric hg hr (Nat.le_mul_of_pos_left r hm)
  change boxSum ν (m*r) / ((m*r:ℕ):ℝ)^2 ≤ slidingConstant * (boxSum ν r / (r:ℝ)^2) at h
  rw [div_le_iff₀ (by positivity),Nat.cast_mul] at h
  have hbox : 2*(6*meshRadius (fine k a)) = m*r := by
    rw [fine_radius]
    simp only [m,r,Nat.mul_assoc]
  have hr' := sum_spinTwoPoint_le hg (fun y (hy : y ∈ board (fine k a)) =>
    sub_mem_double_box hy hx)
  change ∑ y ∈ board (fine k a), twoPoint ν (y-x) ≤
    boxSum ν (2*(6*meshRadius (fine k a))) at hr'
  rw [hbox] at hr'
  refine hr'.trans (h.trans_eq ?_)
  change _ = slidingConstant * (m:ℝ)^2 * boxSum ν r
  field_simp

private theorem row_bound (hν : NonGaussian.Mesh.Input ν) (k : ℕ) (a : Spacing)
    (w : Site → ℝ) :
    spinForm ν (board (fine k a)) w ≤
      cost k * boxSum ν (meshRadius a) * ∑ x ∈ board (fine k a), w x ^ 2 := by
  let H := cost k * boxSum ν (meshRadius a)
  let F (x y : Site) := w x ^ 2 * twoPoint ν (y-x)
  have ht : ∑ x ∈ board (fine k a), ∑ y ∈ board (fine k a), F x y ≤ H * ∑ x ∈ board (fine k a), w x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    unfold F
    rw [← Finset.mul_sum,mul_comm H]
    exact mul_le_mul_of_nonneg_left (row hν hx) (sq_nonneg _)
  have hs : 2 * spinForm ν (board (fine k a)) w ≤
      ∑ x ∈ board (fine k a), ∑ y ∈ board (fine k a), (F x y + F y x) := by
    simp only [spinForm,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have he : twoPoint ν (x-y) = twoPoint ν (y-x) := by
      rw [← neg_sub]
      exact spinTwoPoint_neg hν.reflected.stationary _
    change 2 * (w x * w y * twoPoint ν (y-x)) ≤ _
    unfold F
    rw [he, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (w x - w y)])
      (hν.positive.twoPoint_nonneg _)
  have hh := Finset.sum_comm (s := board (fine k a)) (t := board (fine k a)) (f := fun x y => F y x)
  simp only [Finset.sum_add_distrib] at hs
  rw [hh] at hs
  change spinForm ν (board (fine k a)) w ≤ H * ∑ x ∈ board (fine k a), w x ^ 2
  linarith only [ht,hs]

private theorem unit (hν : NonGaussian.Mesh.Input ν)
    (hD : 0 ≤ D)
    (hu : (z a).val^2 ≤ D * (varianceUnit ν hν.positive.twoPoint_nonneg a).val^2)
    (k : ℕ) :
    cost k * boxSum ν (meshRadius a) * (a.val^3 * (z a).val)^2 ≤
      (cost k * D * 8) * a.val^3 := by
  let R := meshRadius a
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hX : 0 < boxSum ν R := susceptibility_pos hν.positive.twoPoint_nonneg R
  have hc := cost_pos k
  have hm : amplitude ν R ^ 2 * ((R:ℝ)^3 * boxSum ν R) = 1 :=
    amplitude_sq_mul hν.positive.twoPoint_nonneg (meshRadius_pos a)
  have he : amplitude ν R ^ 2 * boxSum ν R = ((R:ℝ)⁻¹)^3 := by
    rw [inv_pow,← one_div,eq_div_iff (pow_ne_zero _ hr.ne')]
    refine Eq.trans ?_ hm
    ring
  have h := mul_le_mul_of_nonneg_left hu (sq_nonneg (a.val^3))
  rw [← mul_pow,mul_left_comm _ D,← mul_pow,cell_volume_mul_unit] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hc.le hX.le)).trans ?_
  calc
    _ = cost k * D * ((R:ℝ)⁻¹)^3 := by rw [← he]; unfold R; ring
    _ ≤ cost k * D * (2*a.val)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_meshRadius_le a) 3) (mul_nonneg hc.le hD)
    _ = _ := by ring

private theorem coordinate (hν : NonGaussian.Mesh.Input ν) (hD : 0 ≤ D)
    (hu : (z a).val^2 ≤ D * (varianceUnit ν hν.positive.twoPoint_nonneg a).val^2) (k : ℕ)
    (f : SpinTest 2) (i : Fin (2:ℕ+).val) :
    2 * (∫ σ, (weightedSpin (board (fine k a)) (weights z a f i) σ i)^2 ∂ν.toMeasure) ≤
      (cost k * D * 8) * (a.val^3 * ∑ x ∈ board (fine k a), ‖f (location a x)‖^2) := by
  rw [hν.symmetric.integral_weightedSpin_sq hν.reflected.stationary]
  rw [show ((2:ℕ+):ℝ) = 2 by norm_num, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (row_bound hν k a _).trans ?_
  have hh : (∑ x ∈ board (fine k a), (weights z a f i x)^2) ≤
      (a.val^3 * (z a).val)^2 * ∑ x ∈ board (fine k a), ‖f (location a x)‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [weights,mul_pow,← sq_abs (f (location a x) i),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ..) _) (sq_nonneg _)
  have hp := cost_pos k
  have hx : 0 < boxSum ν (meshRadius a) := susceptibility_pos hν.positive.twoPoint_nonneg _
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc ((cost k * D * 8))]
  exact mul_le_mul_of_nonneg_right (unit hν hD hu k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy (hν : NonGaussian.Mesh.Input ν) (hS : IsRawField S)
    (hD : 0 ≤ D)
    (hu : (z a).val^2 ≤ D * (varianceUnit ν hν.positive.twoPoint_nonneg a).val^2)
    (hf : Supported k f) :
    (∫ σ, (((z a).val • S a σ) f)^2 ∂ν.toMeasure) ≤
      (2 * (cost k * D * 8)) * ∑' x : Site, a.val^3 * ‖f (location a x)‖^2 := by
  let g (i : Fin (2:ℕ+).val) (σ : SpinConfiguration 2) :=
    weightedSpin (board (fine k a)) (weights z a f i) σ i
  have hg (i) : Continuous (g i) := continuous_weightedSpin_apply ..
  have hi (i) : Integrable (fun σ => 2 * (g i σ)^2) ν.toMeasure :=
    (continuous_const.mul ((hg i).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ((z a).val • S a σ) f = g 0 σ + g 1 σ :=
    (reading hS z a hf σ).trans (Fin.sum_univ_two fun i => g i σ)
  simp_rw [he,mass_sum hf a]
  refine (integral_mono ((((hg 0).add (hg 1)).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hi 0).add (hi 1)) (fun σ => ?_)).trans ?_
  · change (g 0 σ + g 1 σ)^2 ≤ 2*(g 0 σ)^2 + 2*(g 1 σ)^2
    nlinarith only [sq_nonneg (g 0 σ - g 1 σ)]
  simp only [Pi.add_apply]
  rw [integral_add (hi 0) (hi 1),integral_const_mul,integral_const_mul,
    mul_assoc (2:ℝ),two_mul ((cost k * D * 8) * _)]
  exact add_le_add (coordinate hν hD hu k f 0) (coordinate hν hD hu k f 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary
end
