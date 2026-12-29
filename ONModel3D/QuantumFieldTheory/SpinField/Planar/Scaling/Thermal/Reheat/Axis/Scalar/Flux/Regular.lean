module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Conservation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A small scaled shell around either insertion stays in the regular
part of the separated pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical hiding cutoff
open MeasureTheory
open QFTInfra.Foundation (Point radius)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Fixed.Gap.Visitor (unitShell compact_unitShell cutoff cutoff_smooth)

variable {F : Entries} {r : ℝ}

private theorem radius_axis (hr : 0 < r) : radius (axisPoint r) = r := by
  simp [radius, axisPoint, Fin.sum_univ_three, Real.sqrt_sq hr.le]

private theorem shell_separated (hr : 0 < r) {p : Point 2} (hp : p = 0 ∨ p = axisPoint r)
    {s : ℝ} (hs : 0 < s) (hb : 2*s < r) {u : Point 2} (hu : u ∈ unitShell) :
    p+s • u ≠ 0 ∧ p+s • u ≠ axisPoint r := by
  have hlow : s ≤ radius (s • u) := by
    rw [Stress.Geometry.radius_smul hs.le]
    exact le_mul_of_one_le_right hs.le hu.1
  have hhigh : radius (s • u) < r := by
    rw [Stress.Geometry.radius_smul hs.le]
    exact (mul_le_mul_of_nonneg_left hu.2 hs.le).trans_lt (by simpa only [mul_comm] using hb)
  have hzero : s • u ≠ 0 := by
    intro he
    rw [he] at hlow
    exact hs.not_ge (by simpa [radius] using hlow)
  rcases hp with rfl | rfl
  · simp only [zero_add]
    refine ⟨hzero, fun he => ?_⟩
    rw [he, radius_axis hr] at hhigh
    exact (lt_irrefl _ hhigh)
  · constructor
    · intro he
      rw [eq_neg_of_add_eq_zero_right he, Stress.Geometry.radius_neg, radius_axis hr] at hhigh
      exact (lt_irrefl _ hhigh)
    · intro he
      exact hzero (add_left_cancel (he.trans (add_zero _).symm))

theorem PairLaw.shell_continuous (L : PairLaw F r) (hr : 0 < r)
    (p : Point 2) (hp : p = 0 ∨ p = axisPoint r) (s : ℝ) (hs : 0 < s) (hb : 2*s < r)
    (i j : Fin 3) : ContinuousOn (fun u => pairTensor F r i j (p+s • u)) unitShell := by
  have hshift : Continuous (fun u : Point 2 => p+s • u) := by fun_prop
  intro u hu
  obtain ⟨h₀,h₁⟩ := shell_separated hr hp hs hb hu
  exact (ContinuousAt.comp' (f := fun z : Point 2 => p+s • z)
    (L.regular _ h₀ h₁ i j).continuousAt hshift.continuousAt).continuousWithinAt

theorem PairLaw.shell_integrable (L : PairLaw F r) (hr : 0 < r)
    (p : Point 2) (hp : p = 0 ∨ p = axisPoint r) (s : ℝ) (hs : 0 < s) (hb : 2*s < r) :
    IntegrableOn (density (blowUp (pairTensor F r) p s)) unitShell := by
  apply ContinuousOn.integrableOn_compact compact_unitShell
  unfold density blowUp
  have hd (i : Fin 3) : Continuous (fun u : Point 2 => fderiv ℝ cutoff u (Rotation.axis i)) :=
    (cutoff_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).continuousOn.mul (hd i).continuousOn).mul
    (continuousOn_const.mul (L.shell_continuous hr p hp s hs hb i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
