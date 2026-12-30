module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Smear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Packet
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Ring

/-! The isometry of the primitive carries phases to translations, on all
spectral vectors. Smearing is multiplication by the transform. -/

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

variable {σ : Measure EnergyPoint} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {P : QFTInfra.Foundation.Point 2 → ℝ}

private theorem phase_mem (p : Event) : MemLp (fun q => Boost.wave (origin p q)) ⊤ σ :=
  memLp_top_of_bound (by unfold Boost.wave origin; fun_prop) 1 (.of_forall fun q => (Boost.unit _).le)

private def phase (p : Event) : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL σ ⊤ 2 2 ((phase_mem p).toLp _)

private theorem phase_ae (p : Event) (X : Lp ℂ 2 σ) :
    ⇑(phase p X) =ᵐ[σ] fun q => Boost.wave (origin p q) * X q := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((phase_mem p).toLp _) X,(phase_mem p).coeFn_toLp] with z hz he
  exact hz.trans (by rw [he]; rfl)

private theorem kernel_move (b : ℝ) (p : Event) (y : Plane) (q : EnergyPoint) :
    timePhaseSymbol p.1 q * packetEnergyFourierKernel b (p.2+y) q =
      Boost.wave (origin p q) * packetEnergyFourierKernel b y q := by
  simp only [timePhaseSymbol,packetEnergyFourierKernel,Boost.wave,origin,← Complex.exp_add]
  congr 1
  rw [inner_add_right,PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Real.inner_apply]
  push_cast
  ring

/-- A translation is the multiplication by its phase. -/
theorem translate_spectral (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) (p : Event)
    {u F : Lp ℂ 2 σ} (hF : ⇑F =ᵐ[σ] fun q => Boost.wave (origin p q) * u q) :
    translate C V p (J u) = J F := by
  have hp := hw.primitive_orbit h hV
  have key : (translate C V p).comp J.toContinuousLinearMap = J.toContinuousLinearMap.comp (phase p) := by
    refine ContinuousLinearMap.ext_on (Embedding.packet_total hσ) ?_
    rintro _ ⟨⟨⟨b,hb⟩,y⟩,rfl⟩
    have h₀ : cool C 0 = 1 := by simp [cool,h.zero]
    have h₁ : J (Embedding.packet hσ (⟨b,hb⟩,y)) = translate C V (0,y) (primitive w (b,0)) := by
      have hm := hp.moves (b,0) hb 0 le_rfl y
      rw [add_zero,zero_add,h₀] at hm
      rw [hJ]
      refine hm.trans ?_
      change V y _ = C ((0:ℝ):ℂ) (V y _)
      rw [Complex.ofReal_zero,h.zero]
      rfl
    change translate C V p (J (Embedding.packet hσ (⟨b,hb⟩,y))) = J (phase p (Embedding.packet hσ (⟨b,hb⟩,y)))
    rw [h₁]
    have h₂ := DFunLike.congr_fun (translate_add h hV p (0,y)) (primitive w (b,0))
    refine h₂.symm.trans ?_
    rw [packet_translate hw h hV hσ J hJ hb]
    refine congrArg J (Lp.ext ?_)
    filter_upwards [timePhase_apply (p+(0,y)).1 (Embedding.packet hσ (⟨b,hb⟩,(p+(0,y)).2)),
      Embedding.packet_apply hσ (⟨b,hb⟩,(p+(0,y)).2),phase_ae p (Embedding.packet hσ (⟨b,hb⟩,y)),
      Embedding.packet_apply hσ (⟨b,hb⟩,y)] with q e₁ e₂ e₃ e₄
    rw [e₁,e₂,e₃,e₄]
    have h₃ : (p+(0,y)).1 = p.1 := add_zero _
    rw [h₃]
    exact kernel_move b p y q
  have h₁ : phase p u = F := Lp.ext ((phase_ae p u).trans hF.symm)
  rw [← h₁]
  exact DFunLike.congr_fun key u

/-- Smearing is multiplication by the transform. -/
theorem spread_spectral [SFinite σ] (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    {f : Event → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) {u F : Lp ℂ 2 σ}
    (hF : ⇑F =ᵐ[σ] fun q => transform f q * u q) : spread (translate C V) f (J u) = J F := by
  have hm := translate_moves h hV
  refine ext_inner_left ℂ fun x => ?_
  let Y : Lp ℂ 2 σ := J.toContinuousLinearMap.adjoint x
  have hY (Z : Lp ℂ 2 σ) : ⟪x,J Z⟫_ℂ = ∫ q, Z q * conj (Y q) ∂σ := by
    have h₂ : ⟪Y,Z⟫_ℂ = ⟪x,J Z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ Z x
    rw [← h₂,L2.inner_def]
    exact integral_congr_ae (.of_forall fun q => RCLike.inner_apply _ _)
  let g (q : EnergyPoint) := u q * conj (Y q)
  have hg : Integrable g σ :=
    (L2.integrable_inner (𝕜 := ℂ) Y u).congr (.of_forall fun q => RCLike.inner_apply _ _)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hint : Integrable (Function.uncurry fun (p : Event) (q : EnergyPoint) =>
      (f p : ℂ) * (Boost.wave (origin p q) * g q)) (volume.prod σ) := by
    have h₁ : Integrable (fun z : Event × EnergyPoint => (f z.1 : ℂ) * g z.2) (volume.prod σ) :=
      hfi.ofReal.mul_prod hg
    have hmw : Measurable fun z : Event × EnergyPoint => Boost.wave (origin z.1 z.2) := by
      unfold Boost.wave origin
      fun_prop
    refine (h₁.bdd_mul (c := 1) hmw.aestronglyMeasurable (.of_forall fun z => (Boost.unit _).le)).congr
      (.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
  rw [hm.spread_apply hf hc,hY,← integral_inner (hm.integrable hf hc (J u))]
  have h₁ (p : Event) : ⟪x,(f p : ℂ) • translate C V p (J u)⟫_ℂ =
      ∫ q, (f p : ℂ) * (Boost.wave (origin p q) * g q) ∂σ := by
    rw [inner_smul_right,translate_spectral hw h hV hσ J hJ p (phase_ae p u),hY,integral_const_mul]
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [phase_ae p u] with q e₁
    rw [e₁]
    simp only [g]
    ring
  simp only [h₁]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hF] with q hq
  rw [hq,transform,mul_assoc,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [g]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
