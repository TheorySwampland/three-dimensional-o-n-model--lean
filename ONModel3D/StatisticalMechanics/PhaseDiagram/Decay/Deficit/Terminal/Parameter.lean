module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Enlarge

/-! The width exponent is chosen before the polynomial basis. The fixed overlap
constant of the basis only affects the threshold on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset Screen Report

variable {S : Finset Site} {I : Type} [Fintype I] {r R B : ℕ}
  {A d ε η : ℝ} {vec : I → ↥S → ℝ} {layer : I → Fin B} {width side : Fin B → ℝ}

theorem wide_card (hA : 1 ≤ A) (hd : A ≤ d) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hr : (1:ℝ) ≤ r) (hc : Coarse S R r d ε B I vec layer width side)
    (hB : (B:ℝ) ≤ d * Real.log r) (hw : ∀ l, (r:ℝ)^(-A) ≤ width l)
    (hlog : d^2 * Real.log r ≤ (r:ℝ)^A) : (Fintype.card I : ℝ) ≤ (r:ℝ)^(7*A) := by
  have hr' := zero_lt_one.trans_le hr
  have hd₀ : 0 ≤ d := by linarith
  have h (l : Fin B) : (Fintype.card {a // layer a = l} : ℝ) ≤ d * (r:ℝ)^(6*A) := by
    have he : (r:ℝ)^(-(2*A)) ≤ side l := by
      refine le_trans ?_ (hc.side_ge l).2
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hr'.le _) (hw l) (by linarith : 0 ≤ 1+ε))
      rw [← Real.rpow_mul hr'.le]
      exact Real.rpow_le_rpow_of_exponent_le hr (by nlinarith)
    have hs : side l ^ (-(3:ℝ)) ≤ (r:ℝ)^(6*A) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num : (-(3:ℝ)) ≤ 0)).trans_eq ?_
      rw [← Real.rpow_mul hr'.le]
      congr 1
      ring
    rw [Fintype.card_subtype]
    refine (hc.count l).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.rpow_nonneg
      ((Real.rpow_nonneg hr'.le _).trans he) _) (hc.width_le l)).trans hs) hd₀
  have ha := sum_layer layer fun _ => (1:ℝ)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at ha
  rw [ha]
  refine (sum_le_sum fun l _ => h l).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,← mul_assoc]
  have hbd : B*d ≤ (r:ℝ)^A :=
    (mul_le_mul_of_nonneg_right hB hd₀).trans ((le_of_eq (by ring)).trans hlog)
  refine (mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ (r:ℝ)^(6*A))).trans_eq ?_
  rw [← Real.rpow_add hr']
  congr 1
  ring

theorem wide_scale {x W σ : ℝ}
    (hA : 1 ≤ A) (hd : A ≤ d) (hx : 1 ≤ x) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hsmall : A * (4 * η + 2 * ε + 2 * ε * η) ≤ 2/1000)
    (hσ : 0 < σ) (hW : x ^ (-A) ≤ W) (hσW : W ^ (1+ε) ≤ σ) :
    √(σ ^ (1 - 2 * η)) * √(W * σ ^ (-(3:ℝ)) * d * W ^ (1 - 2 * η)) ≤
      d * (A * x ^ (1/1000 : ℝ)) := by
  have h₀ := zero_lt_one.trans_le hA
  have hd₁ := hA.trans hd
  have hw₀ := (Real.rpow_nonneg (by linarith : 0 ≤ x) (-A)).trans hW
  have he := scale_product hA hx hε hη hsmall hσ hW hσW
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ d))
  rw [mul_left_comm d]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hd' : d ≤ d^2 * A := by nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg d)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd'
    (by positivity : 0 ≤ W * σ ^ (-(3:ℝ)))) (by positivity : 0 ≤ W ^ (1-2*η))).trans_eq ?_
  ring

variable {K m a b : ℕ} {P : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
  {p : ℤ} {D τ Y γ c C : ℝ}

theorem Short.range (h : Short P step D R r p a b) : a ≤ b ∧ b ≤ K := by
  rcases h.span with ⟨rfl,rfl⟩ | ⟨l,k,rfl,rfl,hlk,_⟩
  · omega
  · have := Fin.le_def.mp hlk
    omega

theorem Short.change {Ω : Type} [MeasurableSpace Ω] {q : ↥S → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : Short P step D R r p a b) (hq : Regular q μ)
    (hP : Faces P q μ step R Y τ γ c C) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hγ : 0 < γ)
    (hc : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hR : 1 ≤ R)
    (hr : (0:ℝ) < r) (hr' : 2 * (r:ℝ)^(-D) ≤ 1) (hm : (r:ℝ)^D ≤ m)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) {l : ℕ} (hl : a ≤ l) (hl' : l ≤ b)
    (ξ : Record K) : P.cond q μ l (fun ξ _ => (P.cond q μ b (fun _ => F) ξ -
      P.cond q μ l (fun _ => F) ξ) ^ 2) ξ ≤
        4 * (max C 0 + 1) * ((r:ℝ)^(-D)) ^ min γ 1 * P.cond q μ l (fun _ ω => F ω ^ 2) ξ := by
  rcases h.span with ⟨rfl,rfl⟩ | ⟨i,k,rfl,rfl,_,hspan⟩
  · have hl₀ : l = 0 := by omega
    subst l
    have h₀ : 0 ≤ P.cond q μ 0 (fun _ ω => F ω ^ 2) ξ := P.cond_nonneg hq fun _ _ => sq_nonneg _
    have hc₀ := le_max_right C 0
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    rw [Protocol.cond]
    simp only [zero_mul,integral_zero,sum_const_zero,zero_div]
    exact mul_nonneg (by positivity) h₀
  · refine segment_change hq hP hτ hτ' hγ hc hR (Real.rpow_pos_of_pos hr _) hr' ?_
      hspan hF hl hl' ξ
    rw [Real.rpow_neg hr.le,← div_eq_inv_mul,one_le_div (by positivity)]
    exact hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
