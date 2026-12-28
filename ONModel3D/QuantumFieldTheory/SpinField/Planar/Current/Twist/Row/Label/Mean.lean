module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Reading

/-! Average the exchange over a whole near block. The second
term pays a marked diagonal and the first only pays rows within
the same block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open MeasureTheory NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (P : α → I)
    {D B₀ V : Finset α} {K a b : ℝ} (W : Window D K) (y v : I)

def localRow (q : I → ℝ) (i : α) (B : Finset α) : ℝ :=
  (∑ u ∈ B, four G y v (P i) (P u) q) / B.card

theorem mark_site (hq : 0 ≤ q) (hQ : q ≤ 1) (i : α)
    (hr : 0 < response G q v (P i)) (hb : B₀.Nonempty) (hv : V.Nonempty)
    (hd : ∀ w ∈ V, four G v (P w) (P i) (P i) q ≤ a * response G q v (P i))
    (hl : ∀ u ∈ B₀, ∀ w ∈ V, four G v (P w) (P i) (P u) q ≤ b * response G q v (P i)) :
    2 * see G q y v (fun r => (q (P i) - r (P i)) * rectangle G P B₀ V r) ≤
      a * localRow G P y v q i B₀ + b * four G y v (P i) (P i) q := by
  let f (u w : α) := fun r => (q (P i) - r (P i)) * response G r (P w) (P u)
  have hf (u w) : Continuous (f u w) :=
    (continuous_const.sub (continuous_apply _)).mul (continuous_response ..)
  have hh (u) (hu : u ∈ B₀) (w) (hw : w ∈ V) :
      2 * see G q y v (f u w) ≤
        a * four G y v (P i) (P u) q + b * four G y v (P i) (P i) q := by
    apply le_of_mul_le_mul_right _ hr
    refine (time_anchor G y v (P i) (P u) (P w) hq hQ).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (hd w hw) (four_nonneg ..))
      (mul_le_mul_of_nonneg_left (hl u hu w hw) (four_nonneg ..))).trans_eq ?_
    ring
  have hp : 0 < (B₀.card : ℝ) := Nat.cast_pos.mpr hb.card_pos
  have ht : 0 < (V.card : ℝ) := Nat.cast_pos.mpr hv.card_pos

  have he : see G q y v (fun r => (q (P i) - r (P i)) * rectangle G P B₀ V r) =
      (∑ u ∈ B₀, ∑ w ∈ V, see G q y v (f u w)) / ((B₀.card:ℝ) * V.card) := by
    simp only [rectangle, ← mul_div_assoc, Finset.mul_sum, see, integral_div]
    refine congrArg (· / ((B₀.card:ℝ) * V.card)) ?_
    exact (Chain.see_sum G hq y v B₀ (f := fun u r => ∑ w ∈ V, f u w r)
      (fun u => continuous_finsetSum _ fun w _ => hf u w)).trans
        (Finset.sum_congr rfl fun u _ => Chain.see_sum G hq y v V (hf u))
  rw [he, ← mul_div_assoc, div_le_iff₀ (mul_pos hp ht), localRow]
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (hh u hu))).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, mul_add,
    ← Finset.mul_sum]
  field_simp

theorem marked_upper (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : ∀ i ∈ D, 0 < response G q v (P i))
    (hd : ∀ i ∈ D, ∀ w ∈ W.far i, four G v (P w) (P i) (P i) q ≤ a * response G q v (P i))
    (hl : ∀ i ∈ D, ∀ u ∈ W.near i, ∀ w ∈ W.far i,
      four G v (P w) (P i) (P u) q ≤ b * response G q v (P i)) :
    2 * see G q y v (marked G q P W) ≤
      a * (∑ i ∈ D, localRow G P y v q i (W.near i)) + b * diagonal G q D P y v := by
  unfold marked diagonal
  rw [Chain.see_sum G hq _ _ _
    (f := fun i r => (q (P i) - r (P i)) * rectangle G P (W.near i) (W.far i) r)
    (fun i => (continuous_const.sub (continuous_apply _)).mul (continuous_rectangle ..))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    mark_site G P y v hq hQ i (hr i hi) (W.left i hi) (W.right i hi) (hd i hi) (hl i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
