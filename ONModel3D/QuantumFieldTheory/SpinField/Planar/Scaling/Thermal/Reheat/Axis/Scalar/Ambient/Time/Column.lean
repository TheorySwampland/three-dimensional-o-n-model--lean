module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Density

/-! The energy square is the spectral weight of a real-time derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time

open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence (transform transform_along along)
open MeasureTheory Set
open Turn (Event origin)
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law Radial energy)
open scoped ContDiff ENNReal

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

def column (σ : Measure EnergyPoint) : Measure EnergyPoint :=
  σ.withDensity fun z => ENNReal.ofReal (z.1^2)

theorem measurable_energy : Measurable fun z : EnergyPoint => z.1 :=
  measurable_fst

private theorem measurable_weight :
    Measurable fun z : EnergyPoint => ENNReal.ofReal (z.1^2) :=
  ((measurable_energy).pow_const 2).ennreal_ofReal

theorem column_ae {p : EnergyPoint → Prop} (h : ∀ᵐ z ∂column σ, p z) :
    ∀ᵐ z ∂σ, z.1 ≠ 0 → p z := by
  filter_upwards [(ae_withDensity_iff (measurable_weight)).mp h] with z hz hi
  exact hz (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem integral_column (f : EnergyPoint → ℝ) :
    (∫ z, f z ∂column σ) = ∫ z, z.1^2 * f z ∂σ := by
  rw [column,integral_withDensity_eq_integral_toReal_smul (measurable_weight)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul])

def factor (z : EnergyPoint) : ℂ := -(Complex.I * (z.1 : ℂ))

theorem norm_factor (z : EnergyPoint) : ‖factor z‖ = |z.1| := by
  rw [factor,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

private theorem factor_measurable : Measurable (factor) := by
  have := measurable_energy
  unfold factor
  fun_prop

private theorem factor_norm {f : EnergyPoint → ℂ} (hf : Measurable f) :
    eLpNorm (fun z => factor z * f z) 2 σ = eLpNorm f 2 (column σ) := by
  have hg : AEStronglyMeasurable (fun z => factor z * f z) σ :=
    ((factor_measurable).mul hf).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  congr 1
  rw [column,lintegral_withDensity_eq_lintegral_mul _ (measurable_weight) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have he : ‖factor z‖ₑ^(2:ℝ) = ENNReal.ofReal (z.1^2) := by
    rw [← ofReal_norm,norm_factor,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le,
      Real.rpow_two,sq_abs]
  rw [ENNReal.toReal_ofNat,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,he]
  rfl

theorem raised_memLp (u : Lp ℂ 2 (column σ)) :
    MemLp (fun z => factor z * u z) 2 σ := by
  rw [MemLp,factor_norm (Lp.stronglyMeasurable u).measurable]
  exact Lp.eLpNorm_lt_top u

/-- Multiplication by the derivative factor, as an isometry into the scalar space. -/
def raise (σ : Measure EnergyPoint) : Lp ℂ 2 (column σ) →ₗᵢ[ℂ] Lp ℂ 2 σ where
  toFun u := (raised_memLp u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (raised_memLp (u+v)),MemLp.coeFn_toLp (raised_memLp u),
      MemLp.coeFn_toLp (raised_memLp v),column_ae (Lp.coeFn_add u v),
      Lp.coeFn_add ((raised_memLp u).toLp _) ((raised_memLp v).toLp _)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hz : z.1 = 0
    · simp [factor,hz]
    rw [h₄ hz,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (raised_memLp (c•u)),MemLp.coeFn_toLp (raised_memLp u),
      column_ae (Lp.coeFn_smul c u),Lp.coeFn_smul c ((raised_memLp u).toLp _)] with z h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₄,Pi.smul_apply,h₂]
    by_cases hz : z.1 = 0
    · simp [factor,hz]
    rw [h₃ hz,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  norm_map' u := by
    change ‖(raised_memLp u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp,factor_norm (Lp.stronglyMeasurable u).measurable,Lp.norm_def]

theorem raise_apply (u : Lp ℂ 2 (column σ)) :
    ⇑(raise σ u) =ᵐ[σ] fun z => factor z * u z := MemLp.coeFn_toLp (raised_memLp u)

def forward : Event := (1,0)

theorem forward_origin (z : EnergyPoint) : origin forward z = z.1 := by
  simp [origin,forward]

/-- The transform of a real-time derivative has the raised spectral weight. -/
theorem raise_transform {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {u : Lp ℂ 2 (column σ)} (hu : ⇑u =ᵐ[column σ] transform f) :
    ⇑(raise σ u) =ᵐ[σ] transform (along forward f) := by
  filter_upwards [raise_apply u,column_ae hu] with z h₁ h₂
  rw [h₁,transform_along hf hc,forward_origin]
  by_cases hz : z.1 = 0
  · simp [factor,hz]
  rw [h₂ hz,factor]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time
end
