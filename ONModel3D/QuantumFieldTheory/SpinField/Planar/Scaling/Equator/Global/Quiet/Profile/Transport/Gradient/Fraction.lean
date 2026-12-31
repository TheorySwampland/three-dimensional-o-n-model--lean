module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Tactic.Linarith

/-! The derivative is a finite signed lattice probe. Its
coefficients sum to zero on every cover of the smoothing
ball and their absolute sum costs one inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}

def part (F : Frame) (x : Point 2) (i : Fin 3) (z : Site) (y : Point 2) :=
  if Collision.cell (spacing F.t) (x-y) = z then partialKernel F.ρ i y else 0

def fraction (F : Frame) (x : Point 2) (i : Fin 3) (z : Site) :=
  ∫ y, part F x i z y

theorem part_integrable (hρ : 0 < F.ρ) (x : Point 2) (i : Fin 3) (z : Site) :
    Integrable (part F x i z) := by
  have hm : Measurable (fun y => Collision.cell (spacing F.t) (x-y)) :=
    (Collision.measurable_cell (spacing F.t)).comp (measurable_const.sub measurable_id)
  refine ((partial_integrable hρ i).indicator (measurableSet_eq_fun hm (measurable_const (a := z)))).congr ?_
  filter_upwards with y
  by_cases h : Collision.cell (spacing F.t) (x-y) = z <;> simp [indicator,part,h]

theorem cell_near (hρ : 0 < F.ρ) (hy : partialKernel F.ρ i y ≠ 0) (x : Point 2) :
    dist (F.position (Collision.cell (spacing F.t) (x-y))) x ≤ F.ρ + exp (-F.t) := by
  refine (dist_triangle _ (x-y) _).trans ?_
  rw [dist_comm (x-y),dist_eq_norm x,sub_sub_cancel,add_comm F.ρ]
  exact add_le_add (F.position_dist _) (le_of_not_gt fun h => hy (partial_zero hρ h i))

theorem fraction_zero (hρ : 0 < F.ρ) (hd : F.Covers x D) (hz : z ∉ D) (i : Fin 3) :
    fraction F x i z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  unfold part
  split
  next he =>
    by_contra hy
    exact hz (he ▸ hd _ (cell_near hρ hy x))
  rfl

theorem fraction_expand (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) (g : Site → ℝ) :
    (∫ y, partialKernel F.ρ i y * g (Collision.cell (spacing F.t) (x-y))) =
      ∑ z ∈ D, fraction F x i z * g z := by
  let f (z : Site) (y : Point 2) := part F x i z y * g z
  have hi (z : Site) (_ : z ∈ D) : Integrable (f z) := (part_integrable hρ x i z).mul_const _
  rw [show (∑ z ∈ D, fraction F x i z * g z) = ∫ y, ∑ z ∈ D, f z y by
    rw [integral_finsetSum D hi]
    simp only [f,integral_mul_const,fraction]]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change partialKernel F.ρ i y * g (Collision.cell (spacing F.t) (x-y)) = ∑ z ∈ D, f z y
  by_cases h : partialKernel F.ρ i y = 0
  · simp [f,part,h]
  rw [Finset.sum_eq_single_of_mem _ (hd _ (cell_near hρ h x))]
  · simp [f,part]
  intro z _ hz
  simp [f,part,Ne.symm hz]

theorem fraction_mass (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    ∑ z ∈ D, fraction F x i z = 0 := by
  simpa only [mul_one,partial_mass] using (fraction_expand hρ hd i (fun _ => 1)).symm

theorem fraction_cost (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    ∑ z ∈ D, |fraction F x i z| ≤ F.ρ⁻¹ * size i := by
  let g := fun z => if 0 ≤ fraction F x i z then (1:ℝ) else -1
  have he (z) : |fraction F x i z| = fraction F x i z * g z := by
    unfold g
    split
    next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  simp_rw [he]
  rw [← fraction_expand hρ hd i]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (partial_integrable hρ i).abs ?_).trans (partial_cost hρ i)
  filter_upwards with y
  simp only [norm_mul,Real.norm_eq_abs,g]
  split <;> simp

theorem fraction_le (hρ : 0 < F.ρ) (x : Point 2) (i : Fin 3) (z : Site) :
    F.ρ^4 * |fraction F x i z| ≤ size i * ((exp F.t)^3)⁻¹ := by
  let s := Critical.cell (spacing F.t) z
  have hm : MeasurableSet s := (measurableSet_singleton z).preimage (measurable_translationSite _)
  have he : volume.real s = ((exp F.t)^3)⁻¹ := by
    rw [Measure.real,show s = Critical.cell (spacing F.t) z from rfl,volume_cell]
    change exp (-F.t)^3 = _
    rw [exp_neg,inv_pow]
  have hi : Integrable (s.indicator (fun _ : Point 2 => size i)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (by
      have hp : 0 < volume.real s := by rw [he]; positivity
      exact (ENNReal.toReal_pos_iff.mp hp).2.ne))
  rw [fraction,← abs_of_pos (pow_pos hρ 4),← abs_mul,← integral_const_mul,
    ← integral_sub_left_eq_self (fun y => F.ρ^4 * part F x i z y) volume x,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with y
    change ‖F.ρ^4 * part F x i z (x-y)‖ ≤ _
    rw [part,sub_sub_cancel]
    by_cases hz : Collision.cell (spacing F.t) y = z
    · rw [ite_eq_left hz,indicator_of_mem (show y ∈ s from hz),Real.norm_eq_abs,abs_mul,
        abs_of_pos (pow_pos hρ 4)]
      exact partial_bound hρ i _
    rw [ite_eq_right hz,indicator_of_notMem (show y ∉ s from hz),mul_zero,norm_zero]
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,he,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
