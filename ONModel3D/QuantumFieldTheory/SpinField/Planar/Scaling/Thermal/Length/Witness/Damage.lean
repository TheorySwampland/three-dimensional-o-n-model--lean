module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! The complete ordinary bridge also has a small mean loss on the
common window. The estimate includes every stay, in particular any
return to the eventual terminal vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open MeasureTheory NonGaussian.Bridge Chain
open Weak.Loss (damage)
open Packing (density density_pos)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {b : I} {M : ℝ}

theorem average_loss (hq : 0 ≤ q) (a : I) (S : Finset α) (F : α → I)
    (hm : ∀ x ∈ S, response G q b (F x) ≤ M) :
    see G q a b (damage G q S F) ≤
      (S.card:ℝ) * M * ∑ x ∈ S, response G q a (F x) := by
  let f (x y : α) (r : I → ℝ) := response G q (F x) (F y) - response G r (F x) (F y)
  have hf (x y : α) : Continuous (f x y) := continuous_const.sub (continuous_response ..)
  have he (x y : α) : see G q a b (f x y) =
      response G q a b * response G q (F x) (F y) -
        ∫ t, response G (t 0) (F x) (F y) ∂Marked.law G q a b := by
    unfold f
    rw [see_sub G hq a b continuous_const (continuous_response ..),see_const G hq]
    rfl
  have hp (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) :
      2 * see G q a b (f x y) ≤ response G q a (F x) * M + response G q a (F y) * M := by
    rw [he]
    exact (Adaptive.loss_pair G hq a b (F x) (F y)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hm y hy) (response_nonneg ..))
      (mul_le_mul_of_nonneg_left (hm x hx) (response_nonneg ..)))
  have hh := Finset.sum_le_sum (s := S) fun x hx =>
    Finset.sum_le_sum (s := S) fun y hy => hp x hx y hy
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_mul] at hh
  have hu : see G q a b (damage G q S F) =
      ∑ x ∈ S, ∑ y ∈ S, see G q a b (f x y) := by
    refine (see_sum G hq a b S (f := fun x r => ∑ y ∈ S, f x y r)
      (fun x => continuous_finsetSum _ fun y _ => hf x y)).trans ?_
    exact Finset.sum_congr rfl fun x _ => see_sum G hq a b S (hf x)
  rw [hu]
  linarith only [hh]

variable {β : Band} {A : ℝ} {N L i : ℕ} (w : Witness β A N L i)

noncomputable abbrev loss := damage w.base w.q w.window w.sample

theorem low_loss (hL : 3 ≤ L) (hA : 0 < A) :
    see w.base w.q w.a w.b w.loss < density β i / A * (w.window.card : ℝ)^2 *
      (Arrival.visit w.base w.q w.a w.b (Arrival.cube w.z (2^i))).toReal := by
  have hm := average_loss w.base w.clear.nonneg w.a w.window w.sample
    (fun x hx => w.bound _ (w.sample_mem hL x hx))
  have hv := w.card_pos
  have hs := mul_lt_mul_of_pos_right w.strict (sq_pos_of_pos hv)
  rw [Linear.mean] at hs
  refine hm.trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hA.le
  refine lt_of_eq_of_lt ?_ (hs.trans_eq ?_)
  · change A * ((w.window.card:ℝ) * w.M * ∑ x ∈ w.window, response w.base w.q w.a (w.sample x)) =
      A * ((∑ x ∈ w.window, response w.base w.q w.a (w.sample x)) / w.window.card) *
        w.M * (w.window.card:ℝ)^2
    field_simp
  · unfold base
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
