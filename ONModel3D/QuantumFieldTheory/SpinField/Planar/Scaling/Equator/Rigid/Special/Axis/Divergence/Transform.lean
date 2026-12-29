module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpacetimeShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.EventFrame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Tail
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! The spectral transform of a compact real test and of its derivatives.
Every power of the energy is paid by time derivatives of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {f : Event → ℝ} {q C : ℝ}

def transform (f : Event → ℝ) (z : EnergyPoint) : ℂ :=
  ∫ p, (f p : ℂ) * Boost.wave (origin p z)

def along (e : Event) (f : Event → ℝ) (p : Event) : ℝ := fderiv ℝ f p e

theorem along_smooth (hf : ContDiff ℝ ∞ f) (e : Event) : ContDiff ℝ ∞ (along e f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem along_compact (hc : HasCompactSupport f) (e : Event) : HasCompactSupport (along e f) :=
  hc.fderiv_apply ℝ e

theorem along_support (f : Event → ℝ) (e : Event) : tsupport (along e f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ e

private def pairing (z : EnergyPoint) : Event →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => origin p z
      map_add' := fun p r => by simp only [origin,Prod.fst_add,Prod.snd_add,PiLp.add_apply]; ring
      map_smul' := fun c p => by
        simp only [origin,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }

private theorem wave_deriv (z : EnergyPoint) (p : Event) :
    HasFDerivAt (fun p => Boost.wave (origin p z))
      ((Boost.wave (origin p z) * Complex.I) • Complex.ofRealCLM.comp (pairing z)) p := by
  have h := ((Complex.ofRealCLM.comp (pairing z)).hasFDerivAt (x := p)).const_mul Complex.I |>.cexp
  rw [smul_smul] at h
  exact h

private theorem wave_continuous (z : EnergyPoint) : Continuous fun p => Boost.wave (origin p z) :=
  continuous_iff_continuousAt.mpr fun p => (wave_deriv z p).continuousAt

theorem integrable_wave (hf : Continuous f) (hc : HasCompactSupport f) (z : EnergyPoint) :
    Integrable (fun p => (f p : ℂ) * Boost.wave (origin p z)) :=
  ((Complex.continuous_ofReal.comp hf).mul (wave_continuous z)).integrable_of_hasCompactSupport
    ((hc.comp_left Complex.ofReal_zero).mul_right)

theorem transform_along (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (e : Event)
    (z : EnergyPoint) :
    transform (along e f) z = -(Complex.I * (origin e z : ℂ)) * transform f z := by
  let u (p : Event) : ℂ := (f p : ℂ)
  have hd (p : Event) : HasFDerivAt u (Complex.ofRealCLM.comp (fderiv ℝ f p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt
  have he (p : Event) : fderiv ℝ u p e = (along e f p : ℂ) := by rw [(hd p).fderiv]; rfl
  have hw (p : Event) : fderiv ℝ (fun p => Boost.wave (origin p z)) p e =
      Boost.wave (origin p z) * Complex.I * (origin e z : ℂ) := by rw [(wave_deriv z p).fderiv]; rfl
  have hi := integrable_wave hf.continuous hc z
  have : (volume : Measure Event).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure Critical.Rotation.Plane)).IsAddHaarMeasure
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Event))
    (f := u) (g := fun p => Boost.wave (origin p z)) (v := e)
    (by simp_rw [he]
        exact integrable_wave (along_smooth hf e).continuous (along_compact hc e) z)
    (by simp_rw [hw]
        exact (hi.mul_const (Complex.I * (origin e z : ℂ))).congr
          (.of_forall fun p => by dsimp only [u]; ring))
    hi (fun p _ => (hd p).differentiableAt) (fun p _ => (wave_deriv z p).differentiableAt)
  simp_rw [he,hw] at h
  rw [transform,← neg_eq_iff_eq_neg.mpr h,transform,← integral_const_mul,← integral_neg]
  exact integral_congr_ae (.of_forall fun p => by dsimp only [u]; ring)

theorem transform_bound (f : Event → ℝ) (z : EnergyPoint) : ‖transform f z‖ ≤ ∫ p, |f p| := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun p => ?_))
  simp only [norm_mul,Boost.unit,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem decay (N : ℕ) : ∀ (f : Event → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ C : ℝ, ∀ z : EnergyPoint, 0 ≤ z.1 → (1+z.1)^N * ‖transform f z‖ ≤ C := by
  induction N with
  | zero => exact fun _ _ _ => ⟨_,fun z _ => by rw [pow_zero,one_mul]; exact transform_bound _ z⟩
  | succ N ih =>
    intro f hf hc
    obtain ⟨A,hA⟩ := ih f hf hc
    obtain ⟨B,hB⟩ := ih _ (along_smooth hf (1,0)) (along_compact hc (1,0))
    refine ⟨A+B,fun z hz => ?_⟩
    have he : ‖transform (along (1,0) f) z‖ = z.1 * ‖transform f z‖ := by
      have ho : origin (1,0) z = z.1 := by simp [origin]
      rw [transform_along hf hc,ho,norm_mul,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_of_nonneg hz]
    have hs := add_le_add (hA z hz) (hB z hz)
    rw [he] at hs
    exact (by ring : (1+z.1)^(N+1) * ‖transform f z‖ =
      (1+z.1)^N * ‖transform f z‖ + (1+z.1)^N * (z.1 * ‖transform f z‖)).trans_le hs

theorem transform_measurable (hf : Continuous f) : Measurable (transform f) := by
  have h : Continuous (fun p : EnergyPoint × Event => (f p.2 : ℂ) * Boost.wave (origin p.2 p.1)) := by
    unfold Boost.wave origin
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem energy_pos (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q) :
    ∀ᵐ z ∂σ, 0 < z.1 :=
  (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mp
    ((Measure.absolutelyContinuous_of_le_smul hcap).ae_le (Spectral.positive q))

theorem transform_memLp (hq : 0 < q) (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp (transform f) 2 σ := by
  obtain ⟨N,hN⟩ := exists_nat_gt q
  obtain ⟨A,hA⟩ := decay N f hf hc
  have ht := ((Spectral.tail_mem (k := N) hq (by linarith only [hN,hq])).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hcap
  refine ((ht.comp_of_map measurable_fst.aemeasurable).const_mul A).mono
    (transform_measurable hf.continuous).aestronglyMeasurable ?_
  filter_upwards [energy_pos hcap] with z hz
  have hp : 0 < (1+z.1)^N := by positivity
  have hb : ‖transform f z‖ ≤ A * Spectral.tail N z.1 := by
    rw [Spectral.tail,mul_one_div,le_div_iff₀ hp,mul_comm]
    exact hA z hz.le
  exact hb.trans (le_abs_self _)

theorem transform_moment (hq : 0 < q)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    Integrable (fun z => z.1^k * ‖transform f z‖) σ := by
  obtain ⟨N,hN⟩ := exists_nat_gt q
  obtain ⟨A,hA⟩ := decay (N+k) f hf hc
  have ht := ((Spectral.tail_integrable (k := N) hq hN).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hcap
  refine ((ht.comp_measurable measurable_fst).const_mul A).mono'
    ((measurable_fst.pow_const k).mul (transform_measurable hf.continuous).norm).aestronglyMeasurable ?_
  filter_upwards [energy_pos hcap] with z hz
  have hp : 0 < (1+z.1)^N := by positivity
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ z.1^k * ‖transform f z‖)]
  change _ ≤ A * Spectral.tail N z.1
  rw [Spectral.tail,mul_one_div,le_div_iff₀ hp]
  refine le_trans ?_ (hA z hz.le)
  rw [pow_add]
  have hk : z.1^k ≤ (1+z.1)^k := pow_le_pow_left₀ hz.le (by linarith only) k
  nlinarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le (norm_nonneg (transform f z)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
end
