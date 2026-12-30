module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimePhase
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smearing the primitive of a one-form in real time and in the plane is the
multiplication of its packets by the transform of the test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event origin)
open Probe (Clock)
open Local (cool spread)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open Margin (timePhase timePhase_apply timePhaseSymbol)
open scoped Topology InnerProductSpace ContDiff ComplexConjugate

variable {σ : Measure EnergyPoint}

private theorem phase_holomorphic (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1) {g : EnergyPoint → ℂ} (hg : Integrable g σ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ q, g q * Complex.exp (Complex.I * z * q.1) ∂σ) {z | 0 < z.im} ∧
      ContinuousOn (fun z : ℂ => ∫ q, g q * Complex.exp (Complex.I * z * q.1) ∂σ) {z | 0 ≤ z.im} := by
  have hnorm (z : ℂ) (q : EnergyPoint) : ‖Complex.exp (Complex.I * z * q.1)‖ = Real.exp (-(z.im*q.1)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,Complex.mul_im]
  have hm (z : ℂ) : AEStronglyMeasurable (fun q => g q * Complex.exp (Complex.I * z * q.1)) σ :=
    hg.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  refine ⟨fun z hz => ?_,?_⟩
  · have hz' : 0 < z.im := hz
    let δ := z.im/2
    have hδ : 0 < δ := half_pos hz'
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (𝕜 := ℂ)
      (F := fun z q => g q * Complex.exp (Complex.I * z * q.1))
      (F' := fun z q => g q * (Complex.exp (Complex.I * z * q.1) * (Complex.I * q.1)))
      (x₀ := z) (s := Metric.ball z δ) (bound := fun q => ‖g q‖ * δ⁻¹) (Metric.ball_mem_nhds z hδ)
      (.of_forall hm) ?_ ?_ ?_ (hg.norm.mul_const _) ?_
    · exact h.2.differentiableAt.differentiableWithinAt
    · refine hg.norm.mono' (hm z) ?_
      filter_upwards [hσ] with q hq
      rw [norm_mul,hnorm]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz'.le hq)))
    · exact hg.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [hσ] with q hq w hw
      have hw' : δ ≤ w.im := by
        have h₁ := (Complex.abs_im_le_norm (w-z)).trans_lt (by rwa [← dist_eq_norm] : ‖w-z‖ < δ)
        rw [Complex.sub_im] at h₁
        have := (abs_lt.mp h₁).1
        unfold δ at this ⊢
        linarith only [this]
      rw [norm_mul,norm_mul,hnorm,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hq]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h₂ : δ*q.1*Real.exp (-(δ*q.1)) ≤ 1 := by
        have h₃ := (Real.add_one_le_exp (δ*q.1))
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        linarith only [h₃]
      have h₃ : Real.exp (-(w.im*q.1)) ≤ Real.exp (-(δ*q.1)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw' hq))
      refine (mul_le_mul_of_nonneg_right h₃ hq).trans ?_
      rw [← one_div,le_div_iff₀ hδ]
      linarith only [h₂]
    · refine .of_forall fun q w _ => ?_
      have h₁ : HasDerivAt (fun w : ℂ => Complex.I * w * (q.1:ℂ)) (Complex.I * q.1) w := by
        simpa using ((hasDerivAt_id w).const_mul Complex.I).mul_const (q.1:ℂ)
      exact h₁.cexp.const_mul (g q)
  · intro z hz
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖g q‖) (.of_forall hm) ?_ hg.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : 0 ≤ w.im := hw
      filter_upwards [hσ] with q hq
      rw [norm_mul,hnorm]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw' hq)))
    · refine .of_forall fun q => ?_
      have hc : Continuous fun w : ℂ => g q * Complex.exp (Complex.I * w * q.1) := by fun_prop
      exact (hc.tendsto z).mono_left nhdsWithin_le_nhds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {P : QFTInfra.Foundation.Point 2 → ℝ}

/-- Real time acts on packets by phases. -/
theorem packet_translate (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) {b : ℝ} (hb : 0 < b)
    (p : Event) : translate C V p (primitive w (b,0)) =
      J (timePhase p.1 (Embedding.packet hσ (⟨b,hb⟩,p.2))) := by
  have he : ∀ᵐ q ∂σ, 0 ≤ q.1 := by
    filter_upwards [hσ.cone] with q hq
    exact (abs_nonneg _).trans (hq 0)
  have hp := hw.primitive_orbit h hV
  have h₁ : V p.2 (primitive w (b,0)) = J (Embedding.packet hσ (⟨b,hb⟩,p.2)) := by
    have hm := hp.moves (b,0) hb 0 le_rfl p.2
    have h₀ : cool C 0 = 1 := by simp [cool,h.zero]
    rw [add_zero,zero_add,h₀] at hm
    rw [hJ]
    exact hm.symm
  change C (p.1:ℂ) (V p.2 (primitive w (b,0))) = _
  rw [h₁]
  let X := Embedding.packet hσ (⟨b,hb⟩,p.2)
  refine ext_inner_left ℂ fun x => ?_
  let Y : Lp ℂ 2 σ := J.toContinuousLinearMap.adjoint x
  have hY (Z : Lp ℂ 2 σ) : ⟪x,J Z⟫_ℂ = ∫ q, Z q * conj (Y q) ∂σ := by
    have h₂ : ⟪Y,Z⟫_ℂ = ⟪x,J Z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ Z x
    rw [← h₂,L2.inner_def]
    exact integral_congr_ae (.of_forall fun q => RCLike.inner_apply _ _)
  let g (q : EnergyPoint) := X q * conj (Y q)
  have hg : Integrable g σ := by
    have h₂ := L2.integrable_inner (𝕜 := ℂ) Y X
    exact h₂.congr (.of_forall fun q => RCLike.inner_apply _ _)
  obtain ⟨hd,hc⟩ := phase_holomorphic he hg
  have hu := Trace.heat_unique (F := fun z => ⟪x,C z (J X)⟫_ℂ)
    (G := fun z => ∫ q, g q * Complex.exp (Complex.I * z * q.1) ∂σ)
    ((innerSL ℂ x).differentiable.comp_differentiableOn (h.orbit _)) hd
    ((innerSL ℂ x).continuous.comp_continuousOn (h.strong _)) hc (fun s hs => ?_) p.1
  · rw [hu,hY]
    refine integral_congr_ae ?_
    filter_upwards [timePhase_apply p.1 X] with q hq
    rw [hq,timePhaseSymbol]
    ring
  · have h₂ : C ((s:ℂ)*Complex.I) (J X) = J (Embedding.packet hσ (⟨b+s,add_pos hb hs⟩,p.2)) := by
      have hm := hp.moves (b,p.2) hb s hs.le 0
      rw [add_zero,hV.zero] at hm
      rw [hJ,hJ]
      exact hm.symm
    rw [h₂,hY]
    refine integral_congr_ae ?_
    filter_upwards [Embedding.packet_apply hσ (⟨b+s,add_pos hb hs⟩,p.2),Embedding.packet_apply hσ (⟨b,hb⟩,p.2)]
      with q h₃ h₄
    simp only [g,X]
    rw [h₃,h₄,mul_right_comm]
    congr 1
    simp only [packetEnergyFourierKernel]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination -(s:ℂ)*(q.1:ℂ)*Complex.I_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
