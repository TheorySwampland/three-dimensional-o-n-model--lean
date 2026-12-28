module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Exchange

/-! Compare the two exact conditional output probabilities.
First change the deterministic center while reusing the same
centered draws, then exchange individual private laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open UniqueCFT.Report (Law)

variable {A I E : Type} [Fintype A] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : I → Law A) (X : I → A → E) {f : E → ℝ} {L : ℝ}

def input (y : I → A) := ∑ i, X i (y i)

def expected := ∑ i, center (p i) (X i)

def size := (Law.array p).mean fun y => ‖noise p X y‖

theorem size_nonneg : 0 ≤ size p X := (Law.array p).mean_nonneg fun _ => norm_nonneg _

omit [DecidableEq I] in
theorem centered (y : I → A) : expected p X + noise p X y = input X y := by
  rw [expected,noise,← Finset.sum_add_distrib]
  simp only [offset,add_sub_cancel,input]

theorem unshift (f : E → ℝ) : shifted p X f (expected p X) =
    (Law.array p).mean (fun y => f (input X y)) := by
  simp only [shifted,centered]

theorem Control.shift (h : Control f L) (u v : E) :
    |shifted p X f u - shifted p X f v| ≤ |f u - f v| + L * size p X * ‖u-v‖ := by
  let r (y : I → A) := (f (u + noise p X y) - f (v + noise p X y)) - (f u - f v)
  have hs : |(Law.array p).mean r| ≤ L * size p X * ‖u-v‖ := by
    refine ((Law.array p).abs_mean_le r).trans ?_
    have he : L * size p X * ‖u-v‖ =
        (Law.array p).mean (fun y => L * ‖noise p X y‖ * ‖u-v‖) := by
      rw [Law.mean_mul_const,Law.mean_const_mul]
      rfl
    rw [he]
    exact (Law.array p).mean_mono fun _ => h.translate _ _ _
  simp only [r,Law.mean_sub,Law.mean_const] at hs
  exact (abs_sub_le (shifted p X f u) (f u-f v + shifted p X f v) _).trans (by
    rw [add_sub_cancel_right,add_comm,← sub_sub,sub_right_comm]
    exact add_le_add le_rfl hs)

theorem Control.compare (h : Control f L) (w : I → ℝ) (hw : ∀ i a, ‖X i a‖ ≤ w i) :
    |(Law.array p).mean (fun y => f (input X y)) -
      (Law.array q).mean (fun y => f (input X y))| ≤
    |f (expected p X) - f (expected q X)| + L * size p X * ‖expected p X - expected q X‖ +
      ∑ i, 6*L*(w i)^2 * ∑ a, |(p i).mass a - (q i).mass a| := by
  rw [← unshift,← unshift]
  exact (abs_sub_le _ (shifted p X f (expected q X)) _).trans
    (add_le_add (h.shift p X _ _) (h.exchange p X q _ w hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
