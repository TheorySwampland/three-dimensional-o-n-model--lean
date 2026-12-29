module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Approximation
import Mathlib.MeasureTheory.Integral.Prod

/-! The boundary pairings of the entire curve are the inner products
of the two real transported windows with the same spectral test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Filter Complex UniqueCFT.Modular
open Critical.Rotation (EnergyPoint)
open Turn (Event)
open scoped Real InnerProductSpace

variable {σ : Measure EnergyPoint} [IsLocallyFiniteMeasure σ]
    {Y : EnergyPoint → ℂ} {f : Event → ℝ}
    (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1)
    (hp : ∀ p ∈ tsupport f, |p.1| < p.2 0)

omit [IsLocallyFiniteMeasure σ] in
include hσ hp in
private theorem dominated {ζ : ℂ} (hζ : ζ ∈ Borchers.strip) :
    ∀ᵐ p ∂σ.prod (volume : Measure Event), ‖integrand Y f ζ p‖ ≤ ‖Boost.amplitude Y f p‖ := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ)
    (ν := (volume : Measure Event))).ae hσ] with p hz
  by_cases hu : p.2 ∈ tsupport f
  · rw [integrand,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (wave_bound hζ (hp p.2 hu) hz)
  · simp [integrand,Boost.amplitude,image_eq_zero_of_notMem_tsupport hu]

include hσ hp in
theorem sample (hY : Continuous Y) (hk : HasCompactSupport Y) (hf : Continuous f)
    (hc : HasCompactSupport f) {x : Lp ℂ 2 σ} (hx : ⇑x =ᵐ[σ] Y)
    {v w : ℝ → Lp ℂ 2 σ}
    (hl : ∀ s, ⇑(v s) =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (Turn.origin (Turn.lorentz s p) z))
    (hu : ∀ s, ⇑(w s) =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (Turn.origin (Turn.flip (Turn.lorentz s p)) z)) :
    Sample v w x (curve σ Y f) := by
  have hA : Integrable (Boost.amplitude Y f) (σ.prod volume) := Boost.amplitude_integrable
    (hY.integrable_of_hasCompactSupport hk) (hf.integrable_of_hasCompactSupport hc)
  have edge {ζ : ℂ} (hζ : ζ ∈ Borchers.strip) (a : Lp ℂ 2 σ)
      (ha : ⇑a =ᵐ[σ] fun z => ∫ p, (f p : ℂ) * wave ζ p z) :
      curve σ Y f ζ = ⟪x,a⟫_ℂ := by
    have hi : Integrable (integrand Y f ζ) (σ.prod volume) := by
      refine hA.norm.mono' ?_ (dominated hσ hp hζ)
      apply Continuous.aestronglyMeasurable
      unfold integrand Boost.amplitude wave exponent
      fun_prop
    rw [curve,integral_prod _ hi,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha,hx] with z ha' hx'
    rw [ha',hx',RCLike.inner_apply,mul_comm,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p => mul_assoc _ _ _)
  refine ⟨entire hY hk hf hc,⟨_,fun _ hζ => norm_integral_le_of_norm_le hA.norm
    (dominated hσ hp hζ)⟩,?_,?_⟩
  · intro s
    apply edge (Inclusion.base_point s)
    simp_rw [wave_lower]
    exact hl s
  · intro s
    apply edge (Inclusion.top_point s)
    simp_rw [wave_upper]
    exact hu s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
