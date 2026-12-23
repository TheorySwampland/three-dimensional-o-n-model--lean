module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Triangle

/-! Three positive endpoints near one site. The triangle is applied after the graph is weakened, so both sides carry the weight for lost time. A common upper bound for the short pair replaces its actual value and leaves only a nonnegative deficit times the ordinary response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r v κ : I → ℝ} {a b x : I} {n : ℕ} {M : ℝ}

theorem corner (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (hκ : 0 ≤ κ)
    (a x : I) (hM : ∑ b, ∑ c, κ b * κ c * pairResponse g q b c x ≤ M) :
    M * mean g q a x (left v n q) ≤
      4 * (∑ b, κ b * response g q b x) * (∑ b, κ b * mean g q a b (marked v n q x)) +
        response g q a x * (M - 2 * ∑ b, ∑ c, κ b * κ c * mean g q b c (marked v n q x)) := by
  let A (r : I → ℝ) := ∑ b, ∑ c, κ b * κ c * pairResponse g r b c x
  let f := ∑ b, κ b * response g q b x
  let F := response g q a x
  have hF : 0 ≤ F := response_nonneg ..
  have hf : 0 ≤ f := Finset.sum_nonneg fun b _ => mul_nonneg (hκ b) (response_nonneg ..)
  have hA (r : I → ℝ) (hr : 0 ≤ r) : 0 ≤ A r := Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hκ b) (hκ c)) (pairResponse_nonneg g hr ..)
  have hM₀ : 0 ≤ M := (hA q hq).trans hM
  have hreal (r : I → ℝ) (hr : 0 ≤ r) (hr' : r ≤ q) :
      M * response g r a x + F * A r ≤ 2 * f * (∑ b, κ b * pairResponse g r a b x) + F * M := by
    have h₁ : A r ≤ M := (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (pairResponse_mono g hr hr' b c x) (mul_nonneg (hκ b) (hκ c))).trans hM
    have h₂ : response g r a x ≤ F := response_mono g hr' a x
    have h₃ : (∑ b, κ b * response g r b x) ≤ f := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (response_mono g hr' b x) (hκ b)
    have h₄ := window_triangle g hr hκ a x
    have h₅ : 0 ≤ ∑ b, κ b * pairResponse g r a b x := Finset.sum_nonneg fun b _ =>
      mul_nonneg (hκ b) (pairResponse_nonneg g hr ..)
    change A r * response g r a x ≤ _ at h₄
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),h₄,
      mul_le_mul_of_nonneg_right h₃ h₅]
  have hm₁ (a b : I) : Measurable fun r => ENNReal.ofReal (response g r a b) :=
    (continuous_response g a b).measurable.ennreal_ofReal
  have hm₂ (a b : I) : Measurable fun r => ENNReal.ofReal (pairResponse g r a b x / 2) :=
    ((continuous_pairResponse g a b x).div_const 2).measurable.ennreal_ofReal
  have hd := damp_mono g v n hq
    (f := fun r => ENNReal.ofReal M * ENNReal.ofReal (response g r a x) +
      ∑ p : I × I, ENNReal.ofReal (2*F*(κ p.1*κ p.2)) * ENNReal.ofReal (pairResponse g r p.1 p.2 x / 2))
    (h := fun r => (∑ b, ENNReal.ofReal (4*f*κ b) * ENNReal.ofReal (pairResponse g r a b x / 2)) +
      ENNReal.ofReal (F*M)) fun r hr hr' => by
        have hp (a b : I) : 0 ≤ pairResponse g r a b x / 2 :=
          div_nonneg (pairResponse_nonneg g hr a b x) zero_le_two
        have hc (p : I × I) : 0 ≤ 2*F*(κ p.1*κ p.2) :=
          mul_nonneg (by positivity) (mul_nonneg (hκ _) (hκ _))
        have hd (b : I) : 0 ≤ 4*f*κ b := mul_nonneg (by positivity) (hκ b)
        simp only [← ENNReal.ofReal_mul hM₀,← ENNReal.ofReal_mul (hc _),← ENNReal.ofReal_mul (hd _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hc p) (hp _ _),
          ← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (hd b) (hp _ _),
          ← ENNReal.ofReal_add (mul_nonneg hM₀ (response_nonneg ..))
            (Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (hp _ _)),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun b _ => mul_nonneg (hd b) (hp _ _))
            (mul_nonneg hF hM₀)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hreal r hr hr'
        have e₁ : ∑ p : I × I, 2*F*(κ p.1*κ p.2) * (pairResponse g r p.1 p.2 x / 2) = F * A r := by
          rw [Fintype.sum_prod_type,Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by ring
        have e₂ : ∑ b, 4*f*κ b * (pairResponse g r a b x / 2) =
            2 * f * ∑ b, κ b * pairResponse g r a b x := by
          refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Finset.mul_sum _ _ (2*f)).symm
          ring
        rw [e₁,e₂]
        exact h
  rw [damp_add g v n ((hm₁ a x).const_mul _)
      (Finset.measurable_fun_sum _ fun p _ => (hm₂ p.1 p.2).const_mul _),damp_scale g v n (hm₁ a x),
    damp_sum g v n _ _ (fun p : I × I => hm₂ p.1 p.2),
    damp_add g v n (Finset.measurable_fun_sum _ fun b _ => (hm₂ a b).const_mul _) measurable_const,
    damp_sum g v n _ _ (fun b => hm₂ a b),damp_const g hv hs hq hu] at hd
  simp only [damp_response g hv hs hq hu,damp_pair g hv hs hq hu] at hd
  have hl (a b : I) : 0 ≤ mean g q a b (left v n q) :=
    mean_nonneg g hq (fun r h₀ h₁ => (left_mem hv hs n h₀ h₁ hu).1) a b
  have hp (a b : I) : 0 ≤ mean g q a b (marked v n q x) := mean_nonneg g hq
    (fun r h₀ h₁ => mul_nonneg (sub_nonneg.mpr (h₁ x)) (left_mem hv hs n h₀ h₁ hu).1) a b
  have hc (p : I × I) : 0 ≤ 2*F*(κ p.1*κ p.2) :=
    mul_nonneg (by positivity) (mul_nonneg (hκ _) (hκ _))
  have hd' (b : I) : 0 ≤ 4*f*κ b := mul_nonneg (by positivity) (hκ b)
  have hsum : 0 ≤ ∑ b, 4*f*κ b * mean g q a b (marked v n q x) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hd' b) (hp a b)
  change ENNReal.ofReal M * ENNReal.ofReal (mean g q a x (left v n q)) +
      ∑ p : I × I, ENNReal.ofReal (2*F*(κ p.1*κ p.2)) *
        ENNReal.ofReal (mean g q p.1 p.2 (marked v n q x)) ≤
    (∑ b, ENNReal.ofReal (4*f*κ b) * ENNReal.ofReal (mean g q a b (marked v n q x))) +
      ENNReal.ofReal (F*M) at hd
  simp only [← ENNReal.ofReal_mul hM₀,← ENNReal.ofReal_mul (hc _),← ENNReal.ofReal_mul (hd' _)] at hd
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hc p) (hp _ _),
    ← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (hd' b) (hp _ _),
    ← ENNReal.ofReal_add (mul_nonneg hM₀ (hl a x))
      (Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (hp _ _)),
    ← ENNReal.ofReal_add hsum (mul_nonneg hF hM₀),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hsum (mul_nonneg hF hM₀))] at hd
  have e₁ : ∑ p : I × I, 2*F*(κ p.1*κ p.2) * mean g q p.1 p.2 (marked v n q x) =
      F * (2 * ∑ b, ∑ c, κ b * κ c * mean g q b c (marked v n q x)) := by
    rw [Fintype.sum_prod_type,← mul_assoc,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e₂ : ∑ b, 4*f*κ b * mean g q a b (marked v n q x) =
      4 * f * ∑ b, κ b * mean g q a b (marked v n q x) := by
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Finset.mul_sum _ _ (4*f)).symm
    ring
  rw [e₁,e₂] at hd
  change M * mean g q a x (left v n q) ≤ 4 * f * _ + F * _
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
