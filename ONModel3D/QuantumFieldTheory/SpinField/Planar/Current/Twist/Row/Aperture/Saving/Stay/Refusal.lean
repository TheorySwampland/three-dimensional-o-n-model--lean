module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Price

/-! Cost of rejecting one prescribed assignment. The word exception
sees the original bridge in chronological order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Amplitude (rest)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {D H : I → Prop} {T : Test I} {Y : Finset I} {Q : (I → ℝ) → Prop} {m : ℝ}

theorem refusal_price (h : Screen D H T Q m) (hDH : ∀ z, D z → H z)
    (x : I) (U : I × I) (A : List I → Prop)
    (hoff : ∀ u v : List I, u.head? = some x → v.head? = some x → ¬ A (u.reverse++v.tail) →
      (∀ i ∈ rest H u, i ∉ Y) ∧ (∀ i ∈ rest H v, i ∉ Y)) :
    Cut.refusal g D H T x U ≤
      cost g x U (edge Y (4*m) (Z g)) +
      (∑' w, Marked.read g 1 U.1 U.2
        (fun t => if Q t then ENNReal.ofReal (1-t x) else 0) w) +
      (∑' w, if A w then Marked.read g 1 U.1 U.2
        (fun t => ENNReal.ofReal (1-t x)) w else 0) := by
  rw [← end_cost g h.measurable x U,← route_cost g A x U]
  unfold Cut.refusal Cut.full cost
  simp only [← tsum_add,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  by_cases hu : bare g x U.1 u = 0
  · simp only [hu,zero_mul,mul_zero]; exact bot_le
  by_cases hv : bare g x U.2 v = 0
  · simp only [hv,mul_zero,zero_mul]; exact bot_le
  have he := hoff u v (Cut.head_of_bare g hu) (Cut.head_of_bare g hv)
  refine le_trans ?_ (gate_price g Y (4*m) (A (u.reverse++v.tail)) h.measurable x U u v)
  have hw := word_price g h hDH u v (P := A (u.reverse++v.tail))
    (fun ha => (he ha).1) (fun ha => (he ha).2)
  rw [arm,div_eq_mul_inv,mul_comm (Cut.integratePair ..)]
  exact mul_le_mul_left (mul_le_mul_right hw _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
