module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First moment of a truncated representative. Only the first
absolute moment of the small term is needed, while the discarded
layers are estimated by their exponential Hilbert budgets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference Carrier
open Carrier.Feedback (cutoff summed cutoff_error translate_size)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {M a m k : ℕ} {e : Fin M → Site} {c d D : ℝ}
    {v : ∀ l, Word A l → ℝ} {b : Fin M → ∀ l, Word A l → ℝ} {W : Hilbert q}

/-- The truncated statistic differs from the small representative
by the omitted layers of the potential and the translation primitives. -/
theorem scored_error (hQ : Homogeneous q) (hm : a + 1 ≤ m) (hk : 1 ≤ k)
    (hd : 0 < d) (hv : Decays q (2*k) d D v) (he : ∀ j, ‖e j‖ ≤ 1)
    (hb : ∀ j, Decays q (2*k) d D (b j))
    (h : summed q v = W + c • (Hilbert.tests q).one +
      ∑ j, (translate hQ (e j) (summed q (b j)) - summed q (b j))) :
    ‖(Hilbert.tests q).expand (box m) (scored v a m c e b) - W‖ ≤
      (1 + 2 * (M : ℝ)) * (D * exp (-(d * (a + 1 : ℕ)))) := by
  let δ := D * exp (-(d * (a + 1 : ℕ)))
  let H (u : ∀ l, Word A l → ℝ) := summed q u - cutoff q u (16*a)
  have ht {u : ∀ l, Word A l → ℝ} (hu : Decays q (2*k) d D u) : ‖H u‖ ≤ δ := by
    simpa only [show 16*a/16 = a by omega] using cutoff_error hd hk hu (16*a)
  have h₁ : ‖∑ j, (translate hQ (e j) (H (b j)) - H (b j))‖ ≤ (M : ℝ) * (2*δ) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2*δ) fun j _ => ?_).trans_eq ?_)
    · refine (norm_sub_le _ _).trans ?_
      rw [translate_size, two_mul]
      exact add_le_add (ht (hb j)) (ht (hb j))
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₂ : (Hilbert.tests q).expand (box m) (scored v a m c e b) - W =
      -H v + ∑ j, (translate hQ (e j) (H (b j)) - H (b j)) := by
    rw [expand_scored hQ hm he]
    unfold H
    rw [h]
    simp only [map_sub, sum_sub_distrib]
    abel
  rw [h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (ht hv) h₁).trans_eq (by change δ + (M : ℝ) * (2*δ) = (1 + 2*M)*δ; ring)

omit [Nonempty A] in
theorem word_abs_le (F : Word A m → ℝ) (W : Hilbert q) :
    ∑ x, entries q (box m) x * |F x| ≤ (∫ x, |W x| ∂q.toMeasure) +
      ‖(Hilbert.tests q).expand (box m) F - W‖ := by
  let X := (Hilbert.tests q).expand (box m) F
  have hX : (∑ x, entries q (box m) x * |F x|) = ∫ x, |X x| ∂q.toMeasure := by
    refine (Meet.Bulk.cylinder q (fun x => |F x|)).symm.trans (integral_congr_ae ?_)
    filter_upwards [Meet.Terminal.evaluate_word q (box m) F] with x hx
    exact congrArg abs hx.symm
  have hW := ((Lp.memLp W).integrable one_le_two).abs
  have hD := (((Lp.memLp X).sub (Lp.memLp W)).integrable one_le_two).abs
  rw [hX]
  refine le_trans (integral_mono ((Lp.memLp X).integrable one_le_two).abs
    (hW.add hD) fun x => ?_) ?_
  · change |X x| ≤ |W x| + |X x - W x|
    simpa using abs_add_le (W x) (X x - W x)
  refine (integral_add hW hD).trans_le ?_
  exact add_le_add le_rfl (Carrier.integral_abs_sub_le X W)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
