module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Liouville

/-! An entire periodic function whose growth is below the second angular frequency
is a Laurent polynomial of degree one in the period variable, for the angular
modes in summable/laplacian.md. Subtracting the first frequency at each cusp
leaves a bounded function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter Function Complex
open scoped Topology

variable {F : ℂ → ℂ} {T b C R : ℝ}

theorem period_param (hT : 0 < T) : Periodic (Periodic.qParam T) (T : ℂ) := by
  intro z
  have hz : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  unfold Periodic.qParam
  rw [mul_add,add_div,mul_div_cancel_right₀ _ hz,exp_add,exp_two_pi_mul_I,mul_one]

theorem param_neg (T : ℝ) (z : ℂ) : Periodic.qParam T (-z) = (Periodic.qParam T z)⁻¹ := by
  unfold Periodic.qParam
  rw [← exp_neg]
  congr 1
  ring

theorem param_norm (hT : 0 < T) {z : ℂ} (hz : -R ≤ z.im) :
    ‖Periodic.qParam T z‖ ≤ Real.exp (2*Real.pi*R/T) := by
  rw [Periodic.norm_qParam,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [Real.pi_pos]

/-- One frequency removes the growth at the upper cusp. -/
theorem cusp (hT : 0 < T) (hb : b < 2*(2*Real.pi/T)) (hF : Differentiable ℂ F)
    (hp : Periodic F (T : ℂ)) (hB : ∀ z, ‖F z‖ ≤ C * Real.exp (b*|z.im|)) :
    ∃ (L : ℂ) (A K : ℝ), ∀ z : ℂ, A ≤ z.im → ‖F z - L * (Periodic.qParam T z)⁻¹‖ ≤ K := by
  let q := Periodic.qParam T
  have hq : Periodic q (T : ℂ) := period_param hT
  have hd : Differentiable ℂ q := Periodic.differentiable_qParam
  have h0 (z : ℂ) : 0 < ‖q z‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero z)
  let G (z : ℂ) := q z * F z
  have hG : Periodic G (T : ℂ) := hq.mul hp
  have hGd : Differentiable ℂ G := hd.mul hF
  have hi : Tendsto im (comap im atTop) atTop := tendsto_comap
  have hl : Tendsto (fun z : ℂ => C * Real.exp ((b - 2*(2*Real.pi/T)) * z.im))
      (comap im atTop) (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg (sub_neg.mpr hb))).const_mul C
  have hz : Tendsto (fun z => q z * G z) (comap im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [hi.eventually (eventually_ge_atTop (0:ℝ))] with z hz
    have hh := hB z
    rw [abs_of_nonneg hz] at hh
    unfold G q
    rw [norm_mul,norm_mul,Periodic.norm_qParam]
    calc
      _ ≤ Real.exp (-2*Real.pi*z.im/T) *
          (Real.exp (-2*Real.pi*z.im/T) * (C * Real.exp (b*z.im))) := by gcongr
      _ = C * (Real.exp (-2*Real.pi*z.im/T) * Real.exp (-2*Real.pi*z.im/T) *
          Real.exp (b*z.im)) := by ring
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 2
        ring
  have hO := Periodic.exp_decay_of_zero_at_inf hT (f := fun z => q z * G z) (hq.mul hG)
    (.of_forall (hd.mul hGd)) hz
  have hw (z : ℂ) : ‖Real.exp (-2*Real.pi*z.im/T)‖ = ‖q z‖ := by
    rw [Real.norm_eq_abs,Real.abs_exp,← Periodic.norm_qParam]
  have hS : Asymptotics.IsBigO (comap im atTop) G (1 : ℂ → ℝ) := by
    obtain ⟨K,hK⟩ := hO.bound
    refine .of_bound K ?_
    filter_upwards [hK] with z hz
    rw [hw,norm_mul,mul_comm] at hz
    simpa using le_of_mul_le_mul_right hz (h0 z)
  obtain ⟨K,hK⟩ := (Periodic.exp_decay_sub_of_bounded_at_inf hT hG (.of_forall hGd) hS).bound
  obtain ⟨A,hA⟩ := eventually_atTop.1 (eventually_comap.1 hK)
  refine ⟨Periodic.cuspFunction T G 0,A,K,fun z hz => ?_⟩
  have hh := hA z.im hz z rfl
  rw [hw] at hh
  refine le_of_mul_le_mul_right ?_ (h0 z)
  rw [← norm_mul]
  refine (congrArg norm ?_).trans_le hh
  change (F z - _ * (q z)⁻¹) * q z = q z * F z - _
  rw [sub_mul,inv_mul_cancel_right₀ (Periodic.qParam_ne_zero z),mul_comm]

/-- Only the frequencies zero and one survive. -/
theorem laurent (hT : 0 < T) (hb : b < 2*(2*Real.pi/T)) (hF : Differentiable ℂ F)
    (hp : Periodic F (T : ℂ)) (hB : ∀ z, ‖F z‖ ≤ C * Real.exp (b*|z.im|)) :
    ∃ L M c : ℂ, ∀ z, F z = c + L * Periodic.qParam T (-z) + M * Periodic.qParam T z := by
  obtain ⟨L,A,K,hA⟩ := cusp hT hb hF hp hB
  have hn : Periodic (fun z => F (-z)) (T : ℂ) := by
    intro z
    simpa only [neg_add,sub_eq_add_neg] using hp.sub_eq (-z)
  obtain ⟨M,A',K',hA'⟩ := cusp (F := fun z => F (-z)) hT hb
    (hF.comp differentiable_id.neg) hn
    (fun z => by simpa using hB (-z))
  let q := Periodic.qParam T
  have hd : Differentiable ℂ q := Periodic.differentiable_qParam
  let H (z : ℂ) := F z - L * q (-z) - M * q z
  have hH : Differentiable ℂ H :=
    (hF.sub ((hd.comp differentiable_id.neg).const_mul L)).sub (hd.const_mul M)
  let R := max |A| |A'|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  let S := Real.exp (2*Real.pi*R/T)
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  let D := |K| + |K'| + |C| * Real.exp (|b| * R) + (‖L‖ + ‖M‖) * S
  have hD (z : ℂ) : ‖H z‖ ≤ D := by
    have hKn := abs_nonneg K
    have hKn' := abs_nonneg K'
    have hC : 0 ≤ |C| * Real.exp (|b| * R) := by positivity
    have hLS : 0 ≤ ‖L‖ * S := by positivity
    have hMS : 0 ≤ ‖M‖ * S := by positivity
    have hone {z : ℂ} (hz : 0 ≤ z.im) : ‖q z‖ ≤ S :=
      (param_norm hT (R := 0) (by simpa using hz)).trans (by simpa using hS)
    by_cases hu : R ≤ z.im
    · have h₁ := hA z (((le_abs_self _).trans (le_max_left _ _)).trans hu)
      rw [← param_neg] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (hone (hR.trans hu)) (norm_nonneg M)
      rw [← norm_mul] at h₂
      refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      unfold D
      linarith [le_abs_self K]
    by_cases hv : R ≤ (-z).im
    · have h₁ := hA' (-z) (((le_abs_self _).trans (le_max_right _ _)).trans hv)
      rw [← param_neg,neg_neg] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (hone (hR.trans hv)) (norm_nonneg L)
      rw [← norm_mul] at h₂
      have he : H z = (F z - M * q z) - L * q (-z) := by unfold H; ring
      rw [he]
      refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      unfold D
      linarith [le_abs_self K']
    rw [neg_im] at hv
    have hw : |z.im| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₁ : ‖F z‖ ≤ |C| * Real.exp (|b| * R) := by
      refine (hB z).trans ?_
      have hh : b*|z.im| ≤ |b| * R := by
        have := le_abs_self b
        gcongr
      gcongr
      exact le_abs_self C
    have h₂ := mul_le_mul_of_nonneg_left
      (param_norm hT (R := R) (z := -z) (by rw [neg_im]; linarith [abs_le.mp hw])) (norm_nonneg L)
    have h₃ := mul_le_mul_of_nonneg_left
      (param_norm hT (R := R) (z := z) (abs_le.mp hw).1) (norm_nonneg M)
    rw [← norm_mul] at h₂ h₃
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add h₁ h₂)) h₃).trans ?_)
    change |C| * Real.exp (|b| * R) + ‖L‖ * S + ‖M‖ * S ≤ D
    unfold D
    linarith
  refine ⟨L,M,H 0,fun z => ?_⟩
  have he : H z = H 0 := hH.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨D,by rintro _ ⟨w,rfl⟩; exact hD w⟩) z 0
  rw [← he]
  unfold H
  ring

/-- A real even function of period a quarter turn. -/
theorem quarter {p : ℝ → ℝ} (he : ∀ θ, p (-θ) = p θ) (hb : b < 8) (hF : Differentiable ℂ F)
    (hp : Periodic F ((Real.pi/2 : ℝ) : ℂ)) (hB : ∀ z, ‖F z‖ ≤ C * Real.exp (b*|z.im|))
    (hF' : ∀ θ : ℝ, F θ = p θ) : ∃ a c : ℝ, ∀ θ, p θ = a + c * Real.cos (4*θ) := by
  have hT : 0 < Real.pi/2 := by positivity
  have hb' : b < 2*(2*Real.pi/(Real.pi/2)) := by
    rwa [show 2*(2*Real.pi/(Real.pi/2)) = 8 by field_simp; norm_num]
  obtain ⟨L,M,c,h⟩ := laurent hT hb' hF hp hB
  refine ⟨c.re,(L+M).re,fun θ => ?_⟩
  have hq (z : ℂ) : Periodic.qParam (Real.pi/2) z = exp (4*z*I) := by
    unfold Periodic.qParam
    congr 1
    have hz : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have h₁ := h θ
  have h₂ := h (-θ : ℝ)
  rw [hF',hq,hq] at h₁ h₂
  rw [he] at h₂
  have hz : (p θ : ℂ) = c + (L+M) * ((Real.cos (4*θ) : ℝ) : ℂ) := by
    rw [ofReal_cos,Complex.cos]
    push_cast at h₁ h₂ ⊢
    rw [neg_neg] at h₂
    rw [show -(4*(θ:ℂ))*I = 4*(-(θ:ℂ))*I by ring]
    linear_combination (h₁ + h₂)/2
  have hr := congrArg re hz
  rwa [ofReal_re,add_re,re_mul_ofReal] at hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
