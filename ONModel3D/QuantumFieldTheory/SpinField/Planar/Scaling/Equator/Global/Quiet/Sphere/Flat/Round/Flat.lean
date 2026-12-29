module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Taylor
import Mathlib.Tactic.Linarith

/-! The slope of the fixed flat window is a compact real test, and the
same covariance estimate transfers its curvature remainder to the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Set Metric Real
open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {μ : FieldLaw 2} {c Δ : ℝ}

private theorem smooth_flatSlope (Δ : ℝ) : ContDiff ℝ ∞ (flatSlope Δ) := by
  have h : ContDiffOn ℝ ∞ (fun x : Point 2 => firstPartial Δ (0,x)) univ :=
    (first_smooth Δ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => domain_mem le_rfl x)
  rw [show flatSlope Δ = (fun x : Point 2 => firstPartial Δ (0,x)) from
    funext (fun x => first_eq Δ (domain_mem le_rfl x))]
  exact contDiffOn_univ.mp h

private theorem compact_flatSlope (Δ : ℝ) : HasCompactSupport (flatSlope Δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) 2)
    (fun _ hx => not_not.mp fun hy => hx (slope_zero Δ hy))

@[no_expose] def flatSlopeTest (Δ : ℝ) : RealTest :=
  (compact_flatSlope Δ).toSchwartzMap (smooth_flatSlope Δ)

theorem flatSlopeTest_apply (Δ : ℝ) (x : Point 2) : flatSlopeTest Δ x = flatSlope Δ x := by
  unfold flatSlopeTest
  rfl

theorem valued_flat (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1),
      ‖Probe.valued hu (flatTest Δ hs)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := valued_ball hu hΔ
  refine ⟨C,hC,fun {s} hs => ?_⟩
  have hq : ∀ x, ‖flatTest Δ hs x‖ ≤ 1 * (closedBall (0:Point 2) (2*1)).indicator (fun _ => 1) x := by
    intro x
    rw [flatTest_apply,Real.norm_eq_abs,abs_of_nonneg (flatWeight_nonneg Δ hs.1 x),one_mul,mul_one]
    by_cases hx : x ∈ closedBall (0:Point 2) 2
    · rw [indicator_of_mem hx,flatWeight]
      have hsn := hs.1
      have hprod : 0 ≤ s*QFTInfra.Foundation.radius x^2/4 := by positivity
      refine (mul_le_of_le_one_right (rpow_nonneg (by positivity) _)
        (smoothTransition.le_one _)).trans ?_
      exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hprod)
        (by linarith only [hΔ.2])
    · rw [indicator_of_notMem hx,weight_zero Δ hs hx]
  simpa only [one_rpow,mul_one] using h zero_lt_one zero_le_one (flatTest Δ hs) hq

theorem valued_flat_taylor (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1),
      ‖Probe.valued hu (flatTest Δ hs -
        flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩ - s • flatSlopeTest Δ)‖ ≤ C*s^2 := by
  obtain ⟨A,hA,h⟩ := valued_ball hu hΔ
  obtain ⟨B,hB,hflat⟩ := flatWeight_taylor Δ
  refine ⟨A*B,mul_nonneg hA hB,fun {s} hs => ?_⟩
  have hq : ∀ x,
      ‖(flatTest Δ hs - flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩ - s • flatSlopeTest Δ) x‖ ≤
        (B*s^2) * (closedBall (0:Point 2) (2*1)).indicator (fun _ => 1) x := by
    intro x
    simp only [sub_apply,smul_apply,smul_eq_mul,flatTest_apply,flatSlopeTest_apply,Real.norm_eq_abs,mul_one]
    by_cases hx : x ∈ closedBall (0:Point 2) 2 <;> simpa [hx] using hflat s hs x
  simpa only [one_rpow,mul_one,mul_assoc] using
    h zero_lt_one (show 0 ≤ B*s^2 by positivity) _ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
