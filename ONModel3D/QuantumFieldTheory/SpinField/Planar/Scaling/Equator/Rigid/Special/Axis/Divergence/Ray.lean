module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Local
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! If only derivatives of tests are known to be local in a region that
is stable along a ray, the tests themselves are local there. The tail
of the ray integral has no limit vector, since almost no frequency is
orthogonal to the direction of the ray. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Filter Set
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)
open Crossing (Contains)
open scoped ContDiff InnerProductSpace ComplexConjugate Topology

variable {σ : Measure EnergyPoint}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : Set Event} {L : ClosedSubmodule ℝ E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

/-- Every directional derivative of a real test in the region is local. -/
def Derives (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (U : Set Event) (L : ClosedSubmodule ℝ E) : Prop :=
  ∀ (f : Event → ℝ) (e : Event) (v : Lp ℂ 2 σ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ⇑v =ᵐ[σ] transform (along e f) → tsupport f ⊆ U → J v ∈ L

private theorem damped {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ s in Ioi (0:ℝ), (Real.exp (-(a*s)) : ℂ) * Boost.wave (s*x)) = 1 / ((a:ℂ) - Complex.I * x) := by
  have hr : (-(a:ℂ) + Complex.I * x).re < 0 := by simpa using ha
  have he (s : ℝ) : (Real.exp (-(a*s)) : ℂ) * Boost.wave (s*x) =
      Complex.exp ((-(a:ℂ) + Complex.I * x) * s) := by
    rw [Boost.wave,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex_Ioi hr,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    show (a:ℂ) - Complex.I * x = -(-(a:ℂ) + Complex.I * x) by ring,div_neg,neg_div]

private theorem ratio {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖Complex.I * (x:ℂ) / ((a:ℂ) - Complex.I * x)‖ ≤ 1 := by
  have hn : (a:ℂ) - Complex.I * x ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact ha.ne' this
  rw [norm_div,div_le_one (norm_pos_iff.mpr hn),norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]
  simpa using Complex.abs_im_le_norm ((a:ℂ) - Complex.I * x)

private theorem mean [SFinite σ] {φ : EnergyPoint → ℝ} {X : EnergyPoint → ℂ} (hφ : Continuous φ)
    (hX : Integrable X σ) (hY : Integrable (fun z => Complex.I * (φ z : ℂ) * X z) σ)
    (hn : ∀ᵐ z ∂σ, φ z ≠ 0)
    (h : ∀ s : ℝ, 0 ≤ s → (∫ z, Boost.wave (s * φ z) * (Complex.I * (φ z : ℂ) * X z) ∂σ).im = 0) :
    (∫ z, X z ∂σ).im = 0 := by
  let G (a : ℝ) (z : EnergyPoint) := Complex.I * (φ z : ℂ) / ((a:ℂ) - Complex.I * φ z) * X z
  have hzero (a : ℝ) (ha : 0 < a) : (∫ z, G a z ∂σ).im = 0 := by
    let F (s : ℝ) (z : EnergyPoint) : ℂ :=
      (Real.exp (-(a*s)) : ℂ) * (Boost.wave (s * φ z) * (Complex.I * (φ z : ℂ) * X z))
    have hexp : Integrable (fun s : ℝ => (Real.exp (-(a*s)) : ℂ)) (volume.restrict (Ioi 0)) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
        (fun s _ => congrArg Real.exp (neg_mul a s)) measurableSet_Ioi).ofReal
    have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0:ℝ))).prod σ) := by
      have hw : Continuous fun p : ℝ × EnergyPoint => Boost.wave (p.1 * φ p.2) := by
        unfold Boost.wave
        fun_prop
      refine ((hexp.mul_prod hY).bdd_mul (c := 1) hw.aestronglyMeasurable
        (.of_forall fun p => (Boost.unit _).le)).congr (.of_forall fun p => ?_)
      simp only [F,Function.uncurry]
      ring
    have hs := integral_integral_swap hF
    have hr : (∫ s in Ioi (0:ℝ), ∫ z, F s z ∂σ).im = 0 := by
      change RCLike.im (∫ s in Ioi (0:ℝ), ∫ z, Function.uncurry F (s,z) ∂σ) = 0
      rw [← integral_im hF.integral_prod_left]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      change (∫ z, (Real.exp (-(a*s)) : ℂ) *
        (Boost.wave (s * φ z) * (Complex.I * (φ z : ℂ) * X z)) ∂σ).im = 0
      rw [integral_const_mul,Complex.im_ofReal_mul,h s (le_of_lt hs),mul_zero]
    rw [hs] at hr
    refine (congrArg Complex.im (integral_congr_ae (.of_forall fun z => ?_))).trans hr
    change G a z = ∫ s in Ioi (0:ℝ), F s z
    have he : (∫ s in Ioi (0:ℝ), F s z) =
        (∫ s in Ioi (0:ℝ), (Real.exp (-(a*s)) : ℂ) * Boost.wave (s * φ z)) *
          (Complex.I * (φ z : ℂ) * X z) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun s => (mul_assoc _ _ _).symm)
    rw [he,damped ha]
    simp only [G]
    ring
  have hlim : Tendsto (fun a : ℝ => ∫ z, G a z ∂σ) (𝓝[>] 0) (𝓝 (∫ z, -X z ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖X z‖) ?_ ?_ hX.norm ?_
    · refine eventually_mem_nhdsWithin.mono fun a _ => ?_
      refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hX.aestronglyMeasurable
      have := hφ.measurable
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine .of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ratio ha _)
    · filter_upwards [hn] with z hz
      have hz' : (φ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      have hc : Tendsto (fun a : ℝ => (a:ℂ) - Complex.I * φ z) (𝓝[>] 0) (𝓝 (-(Complex.I * φ z))) := by
        have hh := (Complex.continuous_ofReal.tendsto 0).sub_const (Complex.I * (φ z : ℂ))
        rw [Complex.ofReal_zero,zero_sub] at hh
        exact hh.mono_left nhdsWithin_le_nhds
      have hd := ((tendsto_const_nhds (x := Complex.I * (φ z : ℂ))).div hc (neg_ne_zero.mpr
        (mul_ne_zero Complex.I_ne_zero hz'))).mul_const (X z)
      rwa [div_neg,div_self (mul_ne_zero Complex.I_ne_zero hz'),neg_one_mul] at hd
  have him := (Complex.continuous_im.tendsto _).comp hlim
  have hc : Tendsto (fun a : ℝ => (∫ z, G a z ∂σ).im) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun a ha => (hzero a ha).symm)
  have he := tendsto_nhds_unique him hc
  rwa [integral_neg,Complex.neg_im,neg_eq_zero] at he

theorem Derives.ray [CompleteSpace E] [SFinite σ] (h : Derives J U L) {e : Event}
    (hU : ∀ p ∈ U, ∀ r : ℝ, 0 ≤ r → p + r • e ∈ U) (hn : ∀ᵐ z ∂σ, origin e z ≠ 0)
    (hm : ∀ f : Event → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MemLp (transform f) 2 σ) :
    Contains J U L := by
  intro f v hf hc hv hs
  rw [← ClosedSubmodule.symplComp_symplComp_eq (S := L),ClosedSubmodule.mem_symplComp_iff]
  intro y hy
  let u := J.toContinuousLinearMap.adjoint y
  have hread (w : Lp ℂ 2 σ) : ⟪y,J w⟫_ℂ = ∫ z, w z * conj (u z) ∂σ := by
    have he : ⟪u,w⟫_ℂ = ⟪y,J w⟫_ℂ := J.toContinuousLinearMap.adjoint_inner_left _ _
    rw [← he,L2.inner_def]
    exact integral_congr_ae (.of_forall fun z => RCLike.inner_apply (u z) (w z))
  have hi (w : Lp ℂ 2 σ) : Integrable (fun z => w z * conj (u z)) σ :=
    (L2.integrable_inner (𝕜 := ℂ) u w).congr (.of_forall fun z => RCLike.inner_apply (u z) (w z))
  let d := (hm _ (along_smooth hf e) (along_compact hc e)).toLp (transform (along e f))
  have hd : ⇑d =ᵐ[σ] transform (along e f) := MemLp.coeFn_toLp _
  have hd' : ∀ᵐ z ∂σ, d z = -(Complex.I * (origin e z : ℂ) * v z) := by
    filter_upwards [hd,hv] with z h₁ h₂
    rw [h₁,h₂,transform_along hf hc,neg_mul]
    rfl
  have hφ := Margin.continuous_origin_frequency e
  rw [hread]
  refine mean hφ (hi v) ?_ hn ?_
  · refine (hi d).neg.congr ?_
    filter_upwards [hd'] with z hz
    rw [Pi.neg_apply,hz]
    ring
  intro s hs'
  let a := s • e
  let w := Margin.phase (origin a) (Margin.continuous_origin_frequency a) d
  have hw : ⇑w =ᵐ[σ] transform (along e fun p => f (p-a)) := by
    refine (Margin.phase_spacetime_translate (along e f) a d hd).trans (.of_forall fun z => ?_)
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [along,fderiv_comp_sub]
  have hmem := h (fun p => f (p-a)) e w (hf.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight a)) hw (by
      rw [Margin.spacetime_translate_support]
      rintro _ ⟨p,hp,rfl⟩
      exact hU p (hs hp) s hs')
  have him := (ClosedSubmodule.mem_symplComp_iff.mp hy) _ hmem
  have hw' : (⟪y,J w⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm,Complex.conj_im,him,neg_zero]
  rw [hread] at hw'
  have he : (∫ z, w z * conj (u z) ∂σ) = -∫ z, Boost.wave (s * origin e z) *
      (Complex.I * (origin e z : ℂ) * (v z * conj (u z))) ∂σ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Margin.phase_apply (origin a) (Margin.continuous_origin_frequency a) d,hd']
      with z h₁ h₂
    have ho : origin a z = s * origin e z := by
      simp only [a,origin,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul]
      ring
    change Margin.phase (origin a) (Margin.continuous_origin_frequency a) d z * _ = _
    rw [h₁,h₂,ho]
    ring
  rw [he,Complex.neg_im,neg_eq_zero] at hw'
  exact hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
