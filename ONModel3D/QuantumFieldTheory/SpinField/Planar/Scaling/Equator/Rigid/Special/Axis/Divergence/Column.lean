module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Damping
import Mathlib.Tactic.Ring

/-! The spectrum of one transverse derivative of a scalar. Multiplying by
the momentum embeds its Hilbert space, and its energy marginal has a
nondecreasing density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Set
open Turn (Event origin)
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law Radial energy)
open scoped ContDiff ENNReal

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

def column (σ : Measure EnergyPoint) (i : Fin 2) : Measure EnergyPoint :=
  σ.withDensity fun z => ENNReal.ofReal (z.2 i^2)

theorem measurable_momentum (i : Fin 2) : Measurable fun z : EnergyPoint => z.2 i :=
  ((PiLp.continuous_apply 2 _ i).comp continuous_snd).measurable

private theorem measurable_weight (i : Fin 2) :
    Measurable fun z : EnergyPoint => ENNReal.ofReal (z.2 i^2) :=
  ((measurable_momentum i).pow_const 2).ennreal_ofReal

theorem column_ae {i : Fin 2} {p : EnergyPoint → Prop} (h : ∀ᵐ z ∂column σ i, p z) :
    ∀ᵐ z ∂σ, z.2 i ≠ 0 → p z := by
  filter_upwards [(ae_withDensity_iff (measurable_weight i)).mp h] with z hz hi
  exact hz (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem integral_column (i : Fin 2) (f : EnergyPoint → ℝ) :
    (∫ z, f z ∂column σ i) = ∫ z, z.2 i^2 * f z ∂σ := by
  rw [column,integral_withDensity_eq_integral_toReal_smul (measurable_weight i)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul])

theorem integrable_column {i : Fin 2} {f : EnergyPoint → ℝ} :
    Integrable f (column σ i) ↔ Integrable (fun z => z.2 i^2 * f z) σ := by
  rw [column,integrable_withDensity_iff_integrable_smul' (measurable_weight i)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

def factor (i : Fin 2) (z : EnergyPoint) : ℂ := -(Complex.I * (z.2 i : ℂ))

theorem norm_factor (i : Fin 2) (z : EnergyPoint) : ‖factor i z‖ = |z.2 i| := by
  rw [factor,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

private theorem factor_measurable (i : Fin 2) : Measurable (factor i) := by
  have := measurable_momentum i
  unfold factor
  fun_prop

private theorem factor_norm (i : Fin 2) {f : EnergyPoint → ℂ} (hf : Measurable f) :
    eLpNorm (fun z => factor i z * f z) 2 σ = eLpNorm f 2 (column σ i) := by
  have hg : AEStronglyMeasurable (fun z => factor i z * f z) σ :=
    ((factor_measurable i).mul hf).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  congr 1
  rw [column,lintegral_withDensity_eq_lintegral_mul _ (measurable_weight i) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have he : ‖factor i z‖ₑ^(2:ℝ) = ENNReal.ofReal (z.2 i^2) := by
    rw [← ofReal_norm,norm_factor,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le,
      Real.rpow_two,sq_abs]
  rw [ENNReal.toReal_ofNat,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,he]
  rfl

theorem raised_memLp (i : Fin 2) (u : Lp ℂ 2 (column σ i)) :
    MemLp (fun z => factor i z * u z) 2 σ := by
  rw [MemLp,factor_norm i (Lp.stronglyMeasurable u).measurable]
  exact Lp.eLpNorm_lt_top u

/-- Multiplication by the derivative factor, as an isometry into the scalar space. -/
def raise (σ : Measure EnergyPoint) (i : Fin 2) : Lp ℂ 2 (column σ i) →ₗᵢ[ℂ] Lp ℂ 2 σ where
  toFun u := (raised_memLp i u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (raised_memLp i (u+v)),MemLp.coeFn_toLp (raised_memLp i u),
      MemLp.coeFn_toLp (raised_memLp i v),column_ae (Lp.coeFn_add u v),
      Lp.coeFn_add ((raised_memLp i u).toLp _) ((raised_memLp i v).toLp _)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hz : z.2 i = 0
    · simp [factor,hz]
    rw [h₄ hz,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (raised_memLp i (c•u)),MemLp.coeFn_toLp (raised_memLp i u),
      column_ae (Lp.coeFn_smul c u),Lp.coeFn_smul c ((raised_memLp i u).toLp _)] with z h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₄,Pi.smul_apply,h₂]
    by_cases hz : z.2 i = 0
    · simp [factor,hz]
    rw [h₃ hz,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  norm_map' u := by
    change ‖(raised_memLp i u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp,factor_norm i (Lp.stronglyMeasurable u).measurable,Lp.norm_def]

theorem raise_apply (i : Fin 2) (u : Lp ℂ 2 (column σ i)) :
    ⇑(raise σ i u) =ᵐ[σ] fun z => factor i z * u z := MemLp.coeFn_toLp (raised_memLp i u)

def side (i : Fin 2) : Event := (0,EuclideanSpace.single i 1)

theorem side_origin (i : Fin 2) (z : EnergyPoint) : origin (side i) z = z.2 i := by
  fin_cases i <;> simp [origin,side]

/-- The raised window of a test is the transform of its transverse derivative. -/
theorem raise_transform {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 2) {u : Lp ℂ 2 (column σ i)} (hu : ⇑u =ᵐ[column σ i] transform f) :
    ⇑(raise σ i u) =ᵐ[σ] transform (along (side i) f) := by
  filter_upwards [raise_apply i u,column_ae hu] with z h₁ h₂
  rw [h₁,transform_along hf hc,side_origin]
  by_cases hz : z.2 i = 0
  · simp [factor,hz]
  rw [h₂ hz,factor]

def heat (τ : Measure ℝ) : Measure ℝ := τ.withDensity ENNReal.ofReal

theorem marginal [SFinite σ] (h : Law P σ) (ho : Radial P) (hp : ∀ᵐ z ∂σ, 0 < z.1) (i : Fin 2) :
    (column σ i).map Prod.fst = shell (heat (σ.map Prod.fst)) := by
  let τ := σ.map Prod.fst
  have hτ : ∀ᵐ x ∂τ, 0 < x := (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mpr hp
  have hh : ∀ᵐ x ∂heat τ, 0 ≤ x :=
    (withDensity_absolutelyContinuous _ _).ae_le (hτ.mono fun _ hx => hx.le)
  have hread (r : ℝ) (hr : 0 < r) : Integrable (fun x => Real.exp (-(r*x))) (heat τ) ∧
      laplace (heat τ) r = ∫ z, z.1 * Real.exp (-(r*z.1)) ∂σ := by
    have hm : Integrable (fun x => x * Real.exp (-(r*x))) τ :=
      (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr
        ((energy_moment h hr 1).congr (.of_forall fun z =>
          congrArg (· * Real.exp (-(r*z.1))) (pow_one z.1)))
    have he : ∀ᵐ x ∂τ, (ENNReal.ofReal x).toReal • Real.exp (-(r*x)) = x * Real.exp (-(r*x)) := by
      filter_upwards [hτ] with x hx
      rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul]
    constructor
    · rw [heat,integrable_withDensity_iff_integrable_smul' ENNReal.measurable_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hm.congr (he.mono fun _ hx => hx.symm)
    · rw [laplace,heat,integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top),integral_congr_ae he]
      exact integral_map measurable_fst.aemeasurable (by fun_prop)
  have hc (r : ℝ) (hr : 0 < r) :
      Integrable (fun x => Real.exp (-(r*x))) ((column σ i).map Prod.fst) ∧
      laplace ((column σ i).map Prod.fst) r = r⁻¹ * ∫ z, z.1 * Real.exp (-(r*z.1)) ∂σ := by
    obtain ⟨hi,hv⟩ := second h ho hr i
    constructor
    · refine (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr
        (integrable_column.mpr (hi.congr (.of_forall fun z => mul_comm _ _)))
    · rw [laplace,integral_map measurable_fst.aemeasurable (by fun_prop),integral_column,← hv]
      exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have : SFinite (heat τ) := by unfold heat τ; infer_instance
  refine laplace_ext ?_ ((shell_energy hh).mono fun _ hx => hx.le) (hc 1 one_pos).1
    (shell_damp one_pos (hread 1 one_pos).1) fun r hr => ?_
  · refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr ?_
    exact (withDensity_absolutelyContinuous _ _).ae_le (hp.mono fun _ hz => hz.le)
  rw [laplace_shell hr,(hc r hr).2,(hread r hr).2,inv_mul_eq_div]

/-- The density of the derivative counts the energy below each level. -/
theorem marginal_density [SFinite σ] (h : Law P σ) (ho : Radial P)
    (hp : ∀ᵐ z ∂σ, 0 < z.1) (i : Fin 2) :
    ∃ m : ℝ → ℝ≥0∞, Monotone m ∧
      (column σ i).map Prod.fst = (volume.restrict (Ioi (0:ℝ))).withDensity m := by
  let τ := heat (σ.map Prod.fst)
  have : SFinite τ := by unfold τ heat; infer_instance
  refine ⟨fun x => τ (Iio x),fun x y hxy => measure_mono (Iio_subset_Iio hxy),?_⟩
  rw [marginal h ho hp i,density,← restrict_withDensity measurableSet_Ioi]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (volume.withDensity fun x => τ (Iio x)) (Ioi (0:ℝ))ᶜ = 0
  rw [compl_Ioi,withDensity_apply _ measurableSet_Iic,lintegral_eq_zero_iff'
    (Monotone.measurable fun x y hxy => measure_mono (Iio_subset_Iio hxy)).aemeasurable]
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hz : ∀ᵐ y ∂τ, 0 < y := (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mpr hp)
  exact measure_mono_null (fun y hy => not_lt.mpr ((mem_Iio.mp hy).le.trans hx)) (ae_iff.mp hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
end
