module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Cone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The second moment of one momentum in a radial spectrum. Comparing a
small transverse displacement with the change of the Euclidean
distance expresses it by the first moment of the energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Filter Real
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic
open NonGaussian.Harmonic.Spectrum (Law Radial place place_sq energy)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ} {r : ℝ}

theorem energy_moment (h : Law P σ) (hr : 0 < r) (k : ℕ) :
    Integrable (fun z => z.1^k * exp (-(r*z.1))) σ := by
  refine ((h.integrable (half_pos hr)).const_mul (k.factorial * (2/r)^k)).mono'
    (by fun_prop) ?_
  filter_upwards [energy h.cone] with z hz
  have hb := pow_div_factorial_le_exp (x := r/2*z.1) (by positivity) k
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)] at hb
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ z.1^k * exp (-(r*z.1)))]
  have he : exp (-(r*z.1)) = exp (-(r/2*z.1)) * exp (-(r/2*z.1)) := by rw [← exp_add]; ring_nf
  have hp : z.1^k = (2/r)^k * (r/2*z.1)^k := by rw [← mul_pow]; congr 1; field_simp
  calc
    _ = (2/r)^k * (r/2*z.1)^k * exp (-(r/2*z.1)) * exp (-(r/2*z.1)) := by rw [he,← hp]; ring
    _ ≤ (2/r)^k * (exp (r/2*z.1) * k.factorial) * exp (-(r/2*z.1)) * exp (-(r/2*z.1)) := by gcongr
    _ = _ := by rw [show (2/r)^k * (exp (r/2*z.1) * k.factorial) * exp (-(r/2*z.1)) =
          k.factorial * (2/r)^k * (exp (r/2*z.1) * exp (-(r/2*z.1))) by ring,
          ← exp_add,add_neg_cancel,exp_zero,mul_one]

private theorem cosine (h : Law P σ) (ho : Radial P) (hr : 0 < r) (i : Fin 2) (y : ℝ) :
    (∫ z, exp (-(r*z.1)) * cos (y * z.2 i) ∂σ) = ∫ z, exp (-(√(r^2+y^2) * z.1)) ∂σ := by
  let Y : Plane := EuclideanSpace.single i y
  have hl : Magnetic.length (place r Y) = √(r^2+y^2) := by
    have h₂ : Magnetic.length (place r Y)^2 = r^2+y^2 := by
      rw [place_sq]
      simp [Y]
    rw [← h₂,sqrt_sq]
    exact norm_nonneg _
  have hp : 0 < √(r^2+y^2) := sqrt_pos.mpr (by positivity)
  rw [h.laplace hp,← hl,← ho (place r Y)]
  have he := congrArg Complex.re (h.represent r hr Y)
  rw [Complex.ofReal_re] at he
  rw [← he]
  change _ = RCLike.re (∫ z, packetEnergyFourierKernel r Y z ∂σ)
  rw [← integral_re (h.kernel hr Y)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ = (packetEnergyFourierKernel r Y z).re
  simp [packetEnergyFourierKernel,Complex.exp_re,Y,EuclideanSpace.inner_single_right]

private theorem square {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    2 / y^2 * (1 - cos (y*x)) = x^2 * sinc (y*x/2)^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hc : cos (y*x) = 1 - 2 * sin (y*x/2)^2 := by
    have := cos_sq' (y*x/2)
    have h₂ := cos_two_mul (y*x/2)
    rw [show 2*(y*x/2) = y*x by ring] at h₂
    linarith only [this,h₂]
  rw [sinc_of_ne_zero (by positivity : y*x/2 ≠ 0),hc]
  field_simp
  ring

private theorem gap (hr : 0 < r) {y : ℝ} (hy : y ≠ 0) :
    0 < √(r^2+y^2) - r ∧ 2 / y^2 * (√(r^2+y^2) - r) = 2 / (√(r^2+y^2) + r) := by
  have hs : √(r^2+y^2)^2 = r^2+y^2 := sq_sqrt (by positivity)
  have hp : r < √(r^2+y^2) := lt_sqrt_of_sq_lt (by have : 0 < y^2 := by positivity
                                                   linarith only [this])
  refine ⟨sub_pos.mpr hp,?_⟩
  have : 0 < √(r^2+y^2) + r := by linarith only [hp,hr]
  field_simp
  linarith only [hs]

theorem second (h : Law P σ) (ho : Radial P) (hr : 0 < r) (i : Fin 2) :
    Integrable (fun z => exp (-(r*z.1)) * z.2 i^2) σ ∧
      (∫ z, exp (-(r*z.1)) * z.2 i^2 ∂σ) = r⁻¹ * ∫ z, z.1 * exp (-(r*z.1)) ∂σ := by
  have hm : Measurable (fun z : EnergyPoint => z.2 i) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd).measurable
  have hi : Integrable (fun z => exp (-(r*z.1)) * z.2 i^2) σ := by
    refine (energy_moment h hr 2).mono' (by fun_prop) ?_
    filter_upwards [h.cone] with z hz
    rw [Real.norm_of_nonneg (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hz i)).1 (abs_le.mp (hz i)).2)
      (exp_pos _).le
  refine ⟨hi,?_⟩
  let ρ (y : ℝ) := √(r^2+y^2)
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  have hlim : Tendsto ρ (𝓝[≠] 0) (𝓝 r) := by
    have hd := (hρ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    rwa [show ρ 0 = r by simp [ρ,sqrt_sq hr.le]] at hd
  let A (y : ℝ) := ∫ z, exp (-(r*z.1)) * (2 / y^2 * (1 - cos (y * z.2 i))) ∂σ
  have hleft : Tendsto A (𝓝[≠] 0) (𝓝 (∫ z, exp (-(r*z.1)) * z.2 i^2 ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => exp (-(r*z.1)) * z.2 i^2)
      (.of_forall fun y => by fun_prop) ?_ hi (.of_forall fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine .of_forall fun z => ?_
      rw [square hy,Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ?_) (exp_pos _).le
      exact (sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _)
    · have hc : Continuous fun y : ℝ => exp (-(r*z.1)) * (z.2 i^2 * sinc (y*z.2 i/2)^2) := by
        have := continuous_sinc
        fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      simp only [zero_mul,zero_div,sinc_zero,one_pow,mul_one] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [square hy]
  have hright : Tendsto A (𝓝[≠] 0) (𝓝 (∫ z, r⁻¹ * (z.1 * exp (-(r*z.1))) ∂σ)) := by
    have he (y : ℝ) (hy : y ≠ 0) : A y = ∫ z, exp (-(r*z.1)) *
        (2/(ρ y+r) * ((1 - exp (-((ρ y-r)*z.1))) / (ρ y-r))) ∂σ := by
      have hc := cosine h ho hr i y
      have hci : Integrable (fun z => exp (-(r*z.1)) * cos (y * z.2 i)) σ :=
        (h.integrable hr).mul_bdd (c := 1) (by fun_prop) (.of_forall fun z => abs_cos_le_one _)
      have hp : 0 < ρ y := sqrt_pos.mpr (by positivity)
      have h₁ : A y = 2/y^2 * ((∫ z, exp (-(r*z.1)) ∂σ) - ∫ z, exp (-(ρ y*z.1)) ∂σ) := by
        rw [← hc,← integral_sub (h.integrable hr) hci,← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z => by ring)
      rw [h₁,← integral_sub (h.integrable hr) (h.integrable hp),← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      obtain ⟨hg,hg'⟩ := gap hr hy
      have hs : exp (-(ρ y*z.1)) = exp (-(r*z.1)) * exp (-((ρ y-r)*z.1)) := by
        rw [← exp_add]; ring_nf
      dsimp only
      rw [hs,← hg']
      have : ρ y - r ≠ 0 := hg.ne'
      change _ = exp (-(r*z.1)) * (2/y^2 * (ρ y - r) * ((1 - exp (-((ρ y-r)*z.1))) / (ρ y-r)))
      rw [mul_assoc (2/y^2),mul_div_cancel₀ _ this]
      ring
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun y hy => (he y hy).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => r⁻¹ * (z.1 * exp (-(r*z.1)))) (.of_forall fun y => by fun_prop) ?_
      ((by simpa only [pow_one] using energy_moment h hr 1 :
        Integrable (fun z => z.1 * exp (-(r*z.1))) σ).const_mul _)
      (.of_forall fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [energy h.cone] with z hz
      have hg := (gap hr hy).1
      change 0 < ρ y - r at hg
      have hu : (1 - exp (-((ρ y-r)*z.1))) / (ρ y-r) ≤ z.1 := by
        rw [div_le_iff₀ hg]
        linarith only [add_one_le_exp (-((ρ y-r)*z.1))]
      have hl : 0 ≤ (1 - exp (-((ρ y-r)*z.1))) / (ρ y-r) :=
        div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hg.le
      have hc : 2/(ρ y+r) ≤ r⁻¹ := by
        rw [div_le_iff₀ (by linarith only [hg,hr]),inv_mul_eq_div,le_div_iff₀ hr]
        linarith only [hg]
      have hc' : 0 ≤ 2/(ρ y+r) := div_nonneg two_pos.le (by linarith only [hg,hr])
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ exp (-(r*z.1)) * (r⁻¹ * z.1) := by gcongr
        _ = _ := by ring
    · have hd : HasDerivAt (fun d : ℝ => -exp (-(d*z.1))) z.1 0 := by
        have := (((hasDerivAt_id (0:ℝ)).mul_const z.1).neg.exp).neg
        simpa using! this
      have hw : Tendsto (fun y => ρ y - r) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun y hy =>
          (gap hr hy).1.ne'⟩
        simpa only [sub_self] using hlim.sub_const r
      have hq := hd.tendsto_slope.comp hw
      have hs : Tendsto (fun y => 2/(ρ y+r)) (𝓝[≠] 0) (𝓝 r⁻¹) := by
        have : Tendsto (fun y => 2/(ρ y+r)) (𝓝[≠] 0) (𝓝 (2/(r+r))) :=
          tendsto_const_nhds.div (hlim.add_const r) (by positivity)
        rwa [show 2/(r+r) = r⁻¹ by field_simp; ring] at this
      have hh := (hs.mul hq).const_mul (exp (-(r*z.1)))
      rw [show exp (-(r*z.1)) * (r⁻¹ * z.1) = r⁻¹ * (z.1 * exp (-(r*z.1))) by ring] at hh
      refine hh.congr fun y => ?_
      simp only [Function.comp_apply,slope_def_field,zero_mul,neg_zero,exp_zero,sub_zero,sub_neg_eq_add]
      ring
  rw [tendsto_nhds_unique hleft hright,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
