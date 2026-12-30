module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Intertwine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local vector is the limit of its smears with normalized tests near the
origin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event origin)
open Probe (Clock)
open Local (spread)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped Topology ContDiff

variable {σ : Measure EnergyPoint} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {P : QFTInfra.Foundation.Point 2 → ℝ}

private theorem origin_bound (p : Event) (q : EnergyPoint) : |origin p q| ≤ ‖p‖ * (|q.1| + |q.2 0| + |q.2 1|) := by
  have h₁ : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h₂ (i : Fin 2) : |p.2 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
  rw [origin]
  calc
    _ ≤ |p.1*q.1| + |p.2 0*q.2 0| + |p.2 1*q.2 1| := abs_add_three _ _ _
    _ ≤ ‖p‖*|q.1| + ‖p‖*|q.2 0| + ‖p‖*|q.2 1| := by
      simp only [abs_mul]
      have := h₂ 0
      have := h₂ 1
      gcongr
    _ = _ := by ring

private theorem transform_near {φ : Event → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (h₀ : ∀ p, 0 ≤ φ p)
    (h₁ : ∫ p, φ p = 1) {r : ℝ} (hr : ∀ p ∈ tsupport φ, ‖p‖ ≤ r) (q : EnergyPoint) :
    ‖transform φ q - 1‖ ≤ r * (|q.1| + |q.2 0| + |q.2 1|) := by
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hwi : Integrable fun p => (φ p : ℂ) * Boost.wave (origin p q) :=
    hi.ofReal.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by unfold Boost.wave origin; fun_prop))
      (.of_forall fun p => (Boost.unit _).le)
  have h₂ : (1:ℂ) = ∫ p, (φ p : ℂ) := by rw [integral_complex_ofReal,h₁,Complex.ofReal_one]
  have he : transform φ q - 1 = ∫ p, (φ p : ℂ) * Boost.wave (origin p q) - (φ p : ℂ) := by
    rw [h₂]
    exact (integral_sub hwi hi.ofReal).symm
  rw [he]
  refine (norm_integral_le_of_norm_le (hi.mul_const (r * (|q.1| + |q.2 0| + |q.2 1|))) (.of_forall fun p => ?_)).trans_eq
    (by rw [integral_mul_const,h₁,one_mul])
  by_cases hp : p ∈ tsupport φ
  · have h₃ : (φ p : ℂ) * Boost.wave (origin p q) - φ p = φ p * (Boost.wave (origin p q) - 1) := by ring
    rw [h₃,norm_mul,Complex.norm_real,Real.norm_of_nonneg (h₀ p)]
    refine mul_le_mul_of_nonneg_left ?_ (h₀ p)
    have h₄ : ‖Boost.wave (origin p q) - 1‖ ≤ |origin p q| := by
      rw [Boost.wave]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact h₄.trans ((origin_bound p q).trans (mul_le_mul_of_nonneg_right (hr p hp) (by positivity)))
  · rw [image_eq_zero_of_notMem_tsupport hp]
    simp

/-- Smears with normalized tests near the origin approximate the vector. -/
theorem spread_dense [SFinite σ] (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) {m c : ℝ} (hm : 0 < m)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal c • Spectral.weight m) (K : ClosedSubmodule ℝ E)
    {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (e : Event) {v : Lp ℂ 2 σ}
    (hv : ⇑v =ᵐ[σ] transform (Divergence.along e f)) (φ : ℕ → Event → ℝ) (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n)) (h₀ : ∀ n p, 0 ≤ φ n p) (h₁ : ∀ n, ∫ p, φ n p = 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hs : ∀ n, ∀ p ∈ tsupport (φ n), ‖p‖ ≤ r n)
    (hK : ∀ n, ∀ u : Lp ℂ 2 σ, ⇑u =ᵐ[σ] transform (Divergence.along e (φ n)) → spread (translate C V) f (J u) ∈ K) :
    J v ∈ K := by
  have hu (n : ℕ) : MemLp (transform (Divergence.along e (φ n))) 2 σ :=
    transform_memLp hm hcap (along_smooth (hφ n) e) (along_compact (hφc n) e)
  have hT : ∀ q, ‖transform f q‖ ≤ ∫ p, |f p| := transform_bound f
  have hF (n : ℕ) : MemLp (fun q => transform f q * transform (Divergence.along e (φ n)) q) 2 σ :=
    (hu n).of_le_mul (c := ∫ p, |f p|)
      ((transform_measurable hf.continuous).mul (transform_measurable (along_smooth (hφ n) e).continuous)).aestronglyMeasurable
      (.of_forall fun q => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hT q) (norm_nonneg _))
  let F (n : ℕ) : Lp ℂ 2 σ := (hF n).toLp _
  have hFK (n : ℕ) : J (F n) ∈ K := by
    have h₂ := hK n ((hu n).toLp _) (hu n).coeFn_toLp
    rwa [spread_spectral hw h hV hσ J hJ hf.continuous hc (F := F n) (by
      filter_upwards [(hF n).coeFn_toLp,(hu n).coeFn_toLp] with q e₁ e₂
      rw [e₁,e₂])] at h₂
  have hFv (n : ℕ) : ⇑(F n) =ᵐ[σ] fun q => v q * transform (φ n) q := by
    filter_upwards [(hF n).coeFn_toLp,hv] with q e₁ e₂
    rw [e₁,e₂,transform_along hf hc,transform_along (hφ n) (hφc n)]
    ring
  have hle (n : ℕ) (q : EnergyPoint) : ‖transform (φ n) q‖ ≤ 1 := by
    refine (transform_bound (φ n) q).trans_eq ?_
    rw [← h₁ n]
    exact integral_congr_ae (.of_forall fun p => abs_of_nonneg (h₀ n p))
  have hvi : Integrable (fun q => ‖v q‖^2) σ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have hlim : Tendsto F atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n => ∫ q, ‖v q‖^2 * ‖transform (φ n) q - 1‖^2 ∂σ) atTop (𝓝 0) := by
      have h₂ : (∫ q, ‖v q‖^2 * 0 ∂σ) = 0 := by simp
      suffices h₃ : Tendsto (fun n => ∫ q, ‖v q‖^2 * ‖transform (φ n) q - 1‖^2 ∂σ) atTop (𝓝 (∫ q, ‖v q‖^2 * 0 ∂σ)) by
        rwa [h₂] at h₃
      refine tendsto_integral_of_dominated_convergence (fun q => ‖v q‖^2 * 4) (fun n => ?_) (hvi.mul_const 4)
        (fun n => .of_forall fun q => ?_) (.of_forall fun q => ?_)
      · exact hvi.aestronglyMeasurable.mul
          (((transform_measurable (hφ n).continuous).sub_const 1).norm.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h₃ : ‖transform (φ n) q - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith only [hle n q]
        exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans_eq (by norm_num)
      · have h₃ : Tendsto (fun n => ‖transform (φ n) q - 1‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => norm_nonneg _)
            (fun n => transform_near (hφ n).continuous (hφc n) (h₀ n) (h₁ n) (hs n) q) ?_
          simpa using hr.mul_const (|q.1| + |q.2 0| + |q.2 1|)
        simpa using (h₃.pow 2).const_mul (‖v q‖^2)
    have hroot := hsq.sqrt
    rw [Real.sqrt_zero] at hroot
    refine hroot.congr fun n => ?_
    rw [← Real.sqrt_sq (norm_nonneg (F n-v)),lp_sq]
    refine congrArg Real.sqrt (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (F n) v,hFv n] with q e₁ e₂
    rw [e₁,Pi.sub_apply,e₂,← mul_pow,← norm_mul,mul_sub,mul_one]
  exact K.isClosed.mem_of_tendsto ((J.continuous.tendsto v).comp hlim) (.of_forall hFK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
