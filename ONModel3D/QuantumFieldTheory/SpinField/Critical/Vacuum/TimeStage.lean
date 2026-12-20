module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeKernel

/-! Spatial smearing and the distributional time stage in os/time.md,
equation (7). The distribution is zero outside the right half-plane.
Its bound uses the fixed library's flat spatial L¹ convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterVI MeasureTheory Filter
open scoped Topology

namespace TimeKernel

variable {k r : ℕ} {C : ℝ} (K : TimeKernel k C r) {z : OSIITimeGapSpace k}

theorem spatial_integral_norm (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    (∫ y, ‖χ y‖) = osiiSpatialPolynomialWeightedL1 0 (section43SpatialFlatSchwartzCLE 2 k χ) := by
  simp only [osiiSpatialPolynomialWeightedL1,pow_zero,one_mul,section43SpatialFlatSchwartzCLE_apply]
  have h := (OSIIChapterV.section43SpatialFlatCLE_measurePreserving 2 k).integral_comp
    (section43SpatialFlatCLE 2 k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => ‖χ ((section43SpatialFlatCLE 2 k).symm y)‖)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem norm_integral_le (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    ‖∫ y, K.complex z y * χ y‖ ≤ majorant k C r z *
      osiiSpatialPolynomialWeightedL1 0 (section43SpatialFlatSchwartzCLE 2 k χ) := by
  rw [← spatial_integral_norm,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (K.integrable hz χ).norm (χ.integrable.norm.const_mul _) ?_)
  intro y
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (K.bound z hz y) (norm_nonneg _)

def integralForm (hz : z ∈ osiiTimeRightHalfPlane k) :
    SchwartzMap (Section43SpatialSpace 2 k) ℂ →ₗ[ℂ] ℂ where
  toFun χ := ∫ y, K.complex z y * χ y
  map_add' χ ψ := by
    simp only [add_apply,mul_add]
    exact integral_add (K.integrable hz χ) (K.integrable hz ψ)
  map_smul' c χ := by
    simp only [smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (K.complex z _) c]
    exact integral_const_mul _ _

theorem continuous_integralForm (hz : z ∈ osiiTimeRightHalfPlane k) :
    Continuous (K.integralForm hz) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  refine squeeze_zero_norm' (Eventually.of_forall (K.norm_integral_le hz)) ?_
  have hc := ((continuous_osiiSpatialPolynomialWeightedL1Seminorm (k*2) 0).comp
    (section43SpatialFlatSchwartzCLE 2 k).continuous).const_mul (majorant k C r z)
  simpa only [Function.comp_def,← osiiSpatialPolynomialWeightedL1Seminorm_apply,map_zero,mul_zero]
    using hc.tendsto 0

open scoped Classical in
def distribution (z : OSIITimeGapSpace k) : OSIISpatialDistribution 2 k :=
  if hz : z ∈ osiiTimeRightHalfPlane k then
    ⟨K.integralForm hz,K.continuous_integralForm hz⟩
  else 0

theorem distribution_apply (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    K.distribution z χ = ∫ y, K.complex z y * χ y := by
  rw [distribution,dite_eq_left hz]
  rfl

def stage : OSIITimeContinuationStage 2 k where
  carrier := osiiTimeRightHalfPlane k
  carrier_open := isOpen_osiiTimeRightHalfPlane k
  distribution := K.distribution
  weaklyHolomorphic χ := (K.holomorphic_integral χ).congr (fun _ hz => K.distribution_apply hz χ)

theorem stage_apply (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    K.stage.distribution z χ = ∫ y, K.complex z y * χ y :=
  K.distribution_apply hz χ

theorem stage_zero (hz : z ∉ osiiTimeRightHalfPlane k) : K.stage.distribution z = 0 := by
  change K.distribution z = 0
  rw [distribution,dite_eq_right hz]

theorem norm_stage_le (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    ‖K.stage.distribution z χ‖ ≤ C * 3^(r*k*k) * (1+‖z‖)^(k+1) *
      (1+(osiiTimeBoundaryDistance k z)⁻¹)^(2*(k+1)) *
      osiiSpatialPolynomialWeightedL1 0 (section43SpatialFlatSchwartzCLE 2 k χ) := by
  rw [K.stage_apply hz]
  exact K.norm_integral_le hz χ

end TimeKernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
