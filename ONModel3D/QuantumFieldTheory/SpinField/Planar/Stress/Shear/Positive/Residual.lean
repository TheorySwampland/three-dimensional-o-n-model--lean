module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Chord
import Mathlib.Tactic.Module

/-! The even pair is compared to a fixed-axis diameter of identical
length. The latter depends on the pair only through its separation,
so it disappears under any cubic contrast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {v : Points} {J : Set Points} {t : ℝ}

def reference (K : Kernel 2) (Δ : ℝ) (r t : ℝ) : Magnetic K Δ :=
  scaled K Δ (r • north.val) (-(r • north.val)) t

def residual (K : Kernel 2) (Δ : ℝ) (v : Points) (t : ℝ) : Magnetic K Δ :=
  average K Δ v.1 v.2 t - reference K Δ (radius (mid v)) t

def cost (Δ : ℝ) (v : Points) : ℝ :=
  (radius (mid v) ^ (2*Δ))⁻¹ * 2 * radius (mid v)^3 / Real.sqrt (chordScale Δ)

theorem residual_eq (hv : Proper v.1 v.2) (ht : 0 < t) :
    residual K Δ v t = (1/2 : ℝ) • even K Δ v.1 v.2 t +
      (radius (mid v) ^ (2*Δ))⁻¹ •
        (shellState (magneticExtension K) Δ (t * radius (mid v)) (axisOf v hv).val -
          shellState (magneticExtension K) Δ (t * radius (mid v)) north.val) := by
  have hr : 0 < radius (mid v) := radius_pos (half_ne hv.2.2)
  have he := scaled_diameter K Δ (axisOf v hv) _ _ hr ht
  rw [axisOf_eq] at he
  rw [residual, reference, smul_sub, ← he, ← scaled_diameter _ _ north _ _ hr ht,
    average, even, show mid v = half v.1 v.2 from rfl]
  module

theorem residual_le (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hv : Frame v t) (ht : 0 < t) :
    ‖residual K Δ v t‖ ≤ (1/2 : ℝ) * ‖even K Δ v.1 v.2 t‖ +
      cost Δ v * t^3 * Real.sqrt (shearSquare (K 4) Δ (t * radius (mid v))) := by
  have hr : 0 < radius (mid v) := radius_pos (half_ne hv.fits.proper.2.2)
  rw [residual_eq hv.fits.proper ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (shell_difference hc (mul_pos ht hr)
      (hv.small.trans (by norm_num)) _ _) (by positivity)).trans_eq ?_
    rw [Real.sqrt_div' _ (chordScale_pos Δ).le, cost]
    ring

theorem cost_continuous (Δ : ℝ) (hP : Regular J) : ContinuousOn (cost Δ) J := by
  intro v hv
  have hr : radius (mid v) ≠ 0 := (radius_pos (half_ne (hP v hv).2.2)).ne'
  have hd : ContinuousAt (fun z => radius (mid z)) v :=
    (continuous_radius.comp continuous_mid).continuousAt
  have he := hd.rpow_const (p := 2*Δ) (Or.inl hr)
  have hu := he.inv₀ (Real.rpow_pos_of_pos (radius_pos (half_ne (hP v hv).2.2)) _).ne'
  exact (((hu.mul_const 2).mul (hd.pow 3)).div_const _).continuousWithinAt

theorem residual_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsCompact J) (hP : Regular J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ J,
      ‖residual K Δ v t‖ ≤ C * (t^(2*Δ+2) +
        t^3 * Real.sqrt (shearSquare (K 4) Δ (t * radius (mid v)))) := by
  obtain ⟨D,hD,he⟩ := even_uniform hν hS h hJ hP
  obtain ⟨A,hA⟩ := hJ.exists_bound_of_continuousOn (cost_continuous Δ hP)
  refine ⟨D + |A|, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he, frame_eventually hJ hP] with t ht hu hf v hv
  change 0 < t at ht
  refine (residual_le (magneticExtension_conformal hν hS h) (hf v hv) ht).trans ?_
  rw [mul_add, mul_assoc (cost Δ v)]
  refine add_le_add ((mul_le_mul_of_nonneg_left (hu v hv) (by norm_num : (0:ℝ) ≤ 1 / 2)).trans ?_) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) (by positivity)
  · have hle := (le_abs_self _).trans ((hA v hv).trans (le_abs_self A))
    exact mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_left hD.le)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
