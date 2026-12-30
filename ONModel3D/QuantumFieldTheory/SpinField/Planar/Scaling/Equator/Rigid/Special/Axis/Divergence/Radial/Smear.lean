module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Spectral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Hull
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Taylor lifts of the smeared primitive converge to the vector of the
transform of the test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event origin)
open Probe (Clock)
open Local (spread times lift ahead Moves)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open Margin (timePhase timePhase_apply timePhaseSymbol)
open scoped Topology InnerProductSpace ContDiff ComplexConjugate

variable {σ : Measure EnergyPoint} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {P : QFTInfra.Foundation.Point 2 → ℝ}

private theorem kernel_phase (b : ℝ) (p : Event) (q : EnergyPoint) :
    timePhaseSymbol p.1 q * packetEnergyFourierKernel b p.2 q =
      Boost.wave (origin p q) * packetEnergyFourierKernel b 0 q := by
  simp only [timePhaseSymbol,packetEnergyFourierKernel,Boost.wave,origin,inner_zero_right,
    ← Complex.exp_add]
  congr 1
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Real.inner_apply]
  push_cast
  ring

/-- Smearing is multiplication by the transform. -/
theorem spread_packet [SFinite σ] (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) {b : ℝ} (hb : 0 < b)
    {f : Event → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) {F : Lp ℂ 2 σ}
    (hF : ⇑F =ᵐ[σ] fun q => transform f q * packetEnergyFourierKernel b 0 q) :
    spread (translate C V) f (primitive w (b,0)) = J F := by
  have hm := translate_moves h hV
  refine ext_inner_left ℂ fun x => ?_
  let Y : Lp ℂ 2 σ := J.toContinuousLinearMap.adjoint x
  have hY (Z : Lp ℂ 2 σ) : ⟪x,J Z⟫_ℂ = ∫ q, Z q * conj (Y q) ∂σ := by
    have h₂ : ⟪Y,Z⟫_ℂ = ⟪x,J Z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ Z x
    rw [← h₂,L2.inner_def]
    exact integral_congr_ae (.of_forall fun q => RCLike.inner_apply _ _)
  let g (q : EnergyPoint) := packetEnergyFourierKernel b 0 q * conj (Y q)
  have hg : Integrable g σ := by
    refine (L2.integrable_inner (𝕜 := ℂ) Y (Embedding.packet hσ (⟨b,hb⟩,0))).congr ?_
    filter_upwards [Embedding.packet_apply hσ (⟨b,hb⟩,0)] with q hq
    rw [RCLike.inner_apply,hq]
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
  rw [hm.spread_apply hf hc,hY,← integral_inner (hm.integrable hf hc (primitive w (b,0)))]
  have h₁ (p : Event) : ⟪x,(f p : ℂ) • translate C V p (primitive w (b,0))⟫_ℂ =
      ∫ q, (f p : ℂ) * (Boost.wave (origin p q) * g q) ∂σ := by
    rw [inner_smul_right,packet_translate hw h hV hσ J hJ hb,hY,integral_const_mul]
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [timePhase_apply p.1 (Embedding.packet hσ (⟨b,hb⟩,p.2)),
      Embedding.packet_apply hσ (⟨b,hb⟩,p.2)] with q e₁ e₂
    rw [e₁,e₂]
    simp only [g]
    rw [kernel_phase,mul_assoc]
  simp only [h₁]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hF] with q hq
  rw [hq,transform,mul_assoc,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [g]
  ring

theorem transform_times {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : ℕ) (q : EnergyPoint) :
    transform (times f j) q = (-(Complex.I * q.1))^j * transform f q := by
  induction j with
  | zero => simp [times]
  | succ j ih =>
    have h₁ : times f (j+1) = Divergence.along ahead (times f j) := Function.iterate_succ_apply' _ _ _
    have h₂ : origin ahead q = q.1 := by simp [origin,ahead]
    rw [h₁,transform_along (Local.times_smooth hf j) (Local.times_compact hc j),h₂,ih,pow_succ]
    ring

private theorem partial_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ 1 - (∑ j ∈ Finset.range (n+1), x^j/j.factorial) * Real.exp (-x) ∧
      1 - (∑ j ∈ Finset.range (n+1), x^j/j.factorial) * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h₁ := Real.sum_le_exp_of_nonneg hx (n+1)
  have h₂ : 1 ≤ ∑ j ∈ Finset.range (n+1), x^j/j.factorial := by
    have h := Finset.single_le_sum (f := fun j => x^j/(j.factorial:ℝ)) (fun j _ => by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    simpa using h
  have hp := Real.exp_pos (-x)
  have h₃ : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  constructor
  · have h := mul_le_mul_of_nonneg_right h₁ hp.le
    linarith only [h,h₃]
  · have h := mul_le_mul_of_nonneg_right h₂ hp.le
    linarith only [h]

/-- The lifts of the smeared primitive converge to the vector of the
transform. -/
theorem lifts_limit [SFinite σ] (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {v : Lp ℂ 2 σ}
    (hv : ⇑v =ᵐ[σ] transform f) (m : ℝ → ℕ) :
    Tendsto (fun b => lift (fun j => spread (translate C V) (times f j)) (m b) b (primitive w (b,0)))
      (𝓝[>] 0) (𝓝 (J v)) := by
  have hpos : ∀ᵐ q ∂σ, 0 ≤ q.1 := by
    filter_upwards [hσ.cone] with q hq
    exact (abs_nonneg _).trans (hq 0)
  have hvm : MemLp (transform f) 2 σ := (memLp_congr_ae hv).mp (Lp.memLp v)
  let r (b : ℝ) (q : EnergyPoint) : ℝ := (∑ j ∈ Finset.range (m b+1), (b*q.1)^j/j.factorial) * Real.exp (-(b*q.1))
  have hrm (b : ℝ) : Measurable (r b) := by unfold r; fun_prop
  have hr {b : ℝ} (hb : 0 < b) : ∀ᵐ q ∂σ, 0 ≤ 1 - r b q ∧ 1 - r b q ≤ 1 - Real.exp (-(b*q.1)) :=
    hpos.mono fun q hq => partial_exp (mul_nonneg hb.le hq) (m b)
  have hk (b : ℝ) (q : EnergyPoint) : packetEnergyFourierKernel b 0 q = (Real.exp (-(b*q.1)) : ℂ) := by
    simp [packetEnergyFourierKernel]
  have hlift {b : ℝ} (hb : 0 < b) : ∃ F : Lp ℂ 2 σ, (⇑F =ᵐ[σ] fun q => transform f q * (r b q : ℂ)) ∧
      lift (fun j => spread (translate C V) (times f j)) (m b) b (primitive w (b,0)) = J F := by
    have hG (j : ℕ) : MemLp (fun q => transform (times f j) q * packetEnergyFourierKernel b 0 q) 2 σ := by
      refine hvm.of_le_mul (c := j.factorial/b^j) ?_ ?_
      · refine ((transform_measurable (Local.times_smooth hf j).continuous).mul ?_).aestronglyMeasurable
        rw [show packetEnergyFourierKernel b 0 = fun q => ((Real.exp (-(b*q.1)) : ℝ) : ℂ) from funext (hk b)]
        fun_prop
      · filter_upwards [hpos] with q hq
        rw [transform_times hf hc,hk,norm_mul,norm_mul,norm_pow,norm_neg,norm_mul,Complex.norm_I,one_mul,
          Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hq,Real.norm_of_nonneg (Real.exp_pos _).le]
        have h₁ := Real.pow_div_factorial_le_exp (b*q.1) (mul_nonneg hb.le hq) j
        have h₂ : q.1^j * Real.exp (-(b*q.1)) ≤ j.factorial/b^j := by
          rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),← mul_pow,mul_comm q.1]
          rw [div_le_iff₀ (by positivity)] at h₁
          linarith only [h₁]
        calc
          _ = (q.1^j * Real.exp (-(b*q.1))) * ‖transform f q‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    let F := ∑ j ∈ Finset.range (m b+1), ((Complex.I*b)^j / (j.factorial:ℂ)) • (hG j).toLp _
    refine ⟨F,?_,?_⟩
    · have h₁ : ⇑F =ᵐ[σ] ∑ j ∈ Finset.range (m b+1), ⇑(((Complex.I*b)^j / (j.factorial:ℂ)) • (hG j).toLp _) :=
        Lp.coeFn_finsetSum _ _
      have h₂ := ae_all_iff.mpr fun j => (Lp.coeFn_smul ((Complex.I*b)^j / (j.factorial:ℂ)) ((hG j).toLp _)).and
        (hG j).coeFn_toLp
      filter_upwards [h₁,h₂] with q e₁ e₂
      rw [e₁,Finset.sum_apply]
      simp only [r,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(e₂ j).1,Pi.smul_apply,(e₂ j).2,transform_times hf hc,hk,smul_eq_mul]
      have hi : (Complex.I*b)^j * (-(Complex.I*q.1))^j = ((b*q.1:ℝ):ℂ)^j := by
        rw [← mul_pow]
        congr 1
        push_cast
        linear_combination -(b:ℂ)*q.1*Complex.I_sq
      push_cast at hi ⊢
      calc
        _ = ((Complex.I*b)^j * (-(Complex.I*q.1))^j) / (j.factorial:ℂ) * (transform f q * Complex.exp (-(b*q.1))) := by
          ring
        _ = _ := by rw [hi]; ring
    · rw [lift,sum_apply,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_apply,map_smul,spread_packet hw h hV hσ J hJ hb (Local.times_smooth hf j).continuous
        (Local.times_compact hc j) (hG j).coeFn_toLp]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun b => ∫ q, ‖transform f q‖^2 * (1 - r b q)^2 ∂σ) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : (∫ q, ‖transform f q‖^2 * 0 ∂σ) = 0 := by simp
    suffices h : Tendsto (fun b => ∫ q, ‖transform f q‖^2 * (1 - r b q)^2 ∂σ) (𝓝[>] 0)
        (𝓝 (∫ q, ‖transform f q‖^2 * 0 ∂σ)) by rwa [h₀] at h
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖transform f q‖^2)
      (.of_forall fun b => ?_) ?_ ((memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable).mp hvm) ?_
    · exact ((transform_measurable hf.continuous).norm.pow_const 2).aestronglyMeasurable.mul
        ((measurable_const.sub (hrm b)).pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with b hb
      filter_upwards [hr hb] with q hq
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.1 (hq.2.trans ?_))
      linarith only [Real.exp_pos (-(b*q.1))]
    · filter_upwards [hpos] with q hq
      have h₁ : Tendsto (fun b : ℝ => 1 - Real.exp (-(b*q.1))) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun b : ℝ => 1 - Real.exp (-(b*q.1)) := by fun_prop
        have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      have h₂ : Tendsto (fun b => 1 - r b q) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ h₁
        · exact eventually_mem_nhdsWithin.mono fun b hb => (partial_exp (mul_nonneg (le_of_lt hb) hq) (m b)).1
        · exact eventually_mem_nhdsWithin.mono fun b hb => (partial_exp (mul_nonneg (le_of_lt hb) hq) (m b)).2
      have h₃ := (h₂.pow 2).const_mul (‖transform f q‖^2)
      simpa using h₃
  have hroot := hsq.sqrt
  rw [Real.sqrt_zero] at hroot
  refine hroot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨F,hF,he⟩ := hlift hb
  rw [he,← map_sub,LinearIsometry.norm_map,← Real.sqrt_sq (norm_nonneg (F-v)),lp_sq]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub F v,hF,hv] with q e₁ e₂ e₃
  rw [e₁,Pi.sub_apply,e₂,e₃]
  have h₁ : transform f q * (r b q : ℂ) - transform f q = -(transform f q * ((1 - r b q : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h₁,norm_neg,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
