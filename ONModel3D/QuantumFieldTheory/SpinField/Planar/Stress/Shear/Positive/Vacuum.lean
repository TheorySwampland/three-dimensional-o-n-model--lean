module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Uniform
import Mathlib.Tactic.Module

/-! The scalar vacuum coefficient of a pair is fixed by its
separation. After subtraction the entire pair, including its common
translation, has norm of order t^(2Δ). -/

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

def axisOf (v : Points) (hv : Proper v.1 v.2) : Direction :=
  ⟨(radius (mid v))⁻¹ • mid v, by
    have hr : 0 < radius (mid v) := radius_pos (half_ne hv.2.2)
    rw [radius_smul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']⟩

theorem axisOf_eq (hv : Proper v.1 v.2) : radius (mid v) • (axisOf v hv).val = mid v :=
  smul_inv_smul₀ (radius_pos (half_ne hv.2.2)).ne' _

def mean (Δ : ℝ) (v : Points) : ℝ := (radius (mid v) ^ (2*Δ))⁻¹ * shellMean Δ

def fluctuation (K : Kernel 2) (Δ : ℝ) (v : Points) (t : ℝ) : Magnetic K Δ :=
  scaled K Δ v.1 v.2 t - mean Δ v • vacuum K Δ

def central (K : Kernel 2) (Δ : ℝ) (v : Points) (t : ℝ) : Magnetic K Δ :=
  scaled K Δ (mid v) (-(mid v)) t - mean Δ v • vacuum K Δ

theorem central_eq (hv : Proper v.1 v.2) (ht : 0 < t) :
    central K Δ v t = (radius (mid v) ^ (2*Δ))⁻¹ •
      centered K Δ (t * radius (mid v)) (axisOf v hv) := by
  have hr : 0 < radius (mid v) := radius_pos (half_ne hv.2.2)
  have he := scaled_diameter K Δ (axisOf v hv) _ _ hr ht
  rw [axisOf_eq] at he
  rw [central, mean, he, centered, smul_sub, smul_smul]

theorem centered_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (u : Direction)
    (ht : 0 < t) (ht' : t ≤ 1/4) :
    ‖centered K Δ t u‖ ≤ Real.sqrt (8 * (2:ℝ)^(4*Δ)) * t^(2*Δ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [centered_norm_sq (magneticExtension_conformal hν hS h) (Inversion.empty_kernel h.moments)
    h.normalization ht (by linarith), mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast ht.le, show 2*Δ*((2:ℕ):ℝ) = 4*Δ by norm_num; ring]
  exact (shell_bound hν hS h ht ht' u).2

theorem central_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hv : Frame v t) (ht : 0 < t) :
    ‖central K Δ v t‖ ≤ Real.sqrt (8 * (2:ℝ)^(4*Δ)) * t^(2*Δ) := by
  have hr : 0 < radius (mid v) := radius_pos (half_ne hv.fits.proper.2.2)
  rw [central_eq hv.fits.proper ht, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (centered_le hν hS h _ (mul_pos ht hr) hv.small.le).trans_eq ?_
  rw [Real.mul_rpow ht.le hr.le]
  ring

theorem Frame.mono {r : ℝ} (hf : Frame v r) (ht : t ≤ r) : Frame v t := by
  have h (x : Point 2) : t * radius x ≤ r * radius x :=
    mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)
  exact ⟨⟨hf.fits.proper, (h _).trans_lt hf.fits.first, (h _).trans_lt hf.fits.second⟩,
    (h _).trans_lt hf.small⟩

theorem frame_eventually (hJ : IsCompact J) (hP : Regular J) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ J, Frame v t := by
  obtain ⟨r,hr,_,hf⟩ := exists_frame hJ hP
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht v hv
  exact (hf v hv).mono ht.2.le

theorem expansion (K : Kernel 2) (Δ : ℝ) (v : Points) (t : ℝ) :
    fluctuation K Δ v t = central K Δ v t +
      (1/2:ℝ) • (oddPart K Δ v.1 v.2 t + even K Δ v.1 v.2 t) := by
  unfold fluctuation central oddPart even mid
  module

theorem fluctuation_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsCompact J) (hP : Regular J) :
    UniformPower J (fluctuation K Δ) (2*Δ) := by
  obtain ⟨C,hC,ho⟩ := odd_uniform hν hS h hJ hP
  obtain ⟨D,hD,he⟩ := even_uniform hν hS h hJ hP
  refine ⟨Real.sqrt (8 * (2:ℝ)^(4*Δ)) + (1/2)*(C+D), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), ho, he, frame_eventually hJ hP]
    with t ht hu hw hf v hv
  rw [expansion, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add (central_le hν hS h (hf v hv) ht.1) ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2), mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((hu v hv).trans ?_) ((hw v hv).trans ?_))) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)) hC.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)) hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
