module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Real
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertRealEdge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Tests supported inside a time interval are determined by limits on slabs
whose centres lie inside the same interval. The thickness may tend to zero
much faster than the spatial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.MagneticNet
open SCV (translateSchwartz)
open scoped Topology

theorem slabs_ext {s : ℝ} {g : HeatGap s} {f : RealTest} (hf : HasCompactSupport ⇑f)
    (hi : g.Inside f) (L : RealTest →L[ℝ] ℂ)
    (h : ∀ (k : ℕ) (t : ℝ), t ∈ Ioo g.a g.b → ∀ y : Plane,
      Tendsto (fun n => L (independentSlab n k t y)) atTop (𝓝 0))
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ (n : ℕ) (t : ℝ), t ∈ Ioo g.a g.b → ∀ y : Plane,
      ‖L (independentSlab n k t y)‖ ≤ B) : L f = 0 := by
  let D := complexifyFunctional L
  let F (k n : ℕ) (x : Point 2) :=
    D (translateSchwartz (-x) (JointField.complexify (mixedKernel n k))) * (f x : ℂ)
  have ht (k : ℕ) : Tendsto (fun n => ∫ x, F k n x) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := hb k
    have hf' : Integrable (⇑f) volume := f.continuous.integrable_of_hasCompactSupport hf
    rw [← integral_zero (μ := (volume : Measure (Point 2))) (G := ℂ)]
    refine tendsto_integral_of_dominated_convergence (fun x => B * ‖f x‖) (fun n => ?_)
      (hf'.norm.const_mul B) (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · have he := (OSReconstruction.continuous_translateSchwartz_unrestricted
        (JointField.complexify (mixedKernel n k))).comp continuous_neg
      exact ((D.continuous.comp he).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable
    · by_cases hx : f x = 0
      · simp [F,hx]
      dsimp only [F,D]
      rw [norm_mul,mixedKernel_translate,complexifyFunctional_apply,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hB n (x 0) (hi _ (subset_tsupport _ hx)) _) (norm_nonneg _)
    · by_cases hx : f x = 0
      · simp [F,hx]
      simpa only [F,D,mixedKernel_translate,complexifyFunctional_apply,zero_mul] using
        (h k (x 0) (hi _ (subset_tsupport _ hx)) (Transfer.swap (Reading.event x).2)).mul_const (f x : ℂ)
  have hu (k : ℕ) : ∃ n ≥ k, ‖∫ x, F k n x‖ ≤ 1 / ((k : ℝ) + 1) :=
    ((eventually_ge_atTop k).and ((ht k).norm.eventually_le_const (by rw [norm_zero]; positivity))).exists
  choose N hN hn using hu
  have hz : Tendsto (fun k => ∫ x, F k (N k) x) atTop (𝓝 0) :=
    squeeze_zero_norm hn tendsto_one_div_add_atTop_nhds_zero_nat
  have he := (mixedIdentity N hN).tendsto_integral_apply_translate_test_mul
    (JointField.complexify f) (compact_complexify f hf) D
  exact (complexifyFunctional_apply L f).symm.trans (tendsto_nhds_unique he hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap
