module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When every exterior word retains its true probability, restoring the exterior tilt costs only the missing positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact

open Finset hiding expect
open Reference MeasureTheory
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt)
open Shield.Frontier.Letter.Physical.TreeLaw (full_pressure)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {M : Finset Site} {T : Tilt (Word A m)} {t δ K B : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem product_le (h : T.Disk δ K) (ht : |t| < δ) (hM : M ⊆ T.zone) (x : Site → Word A m) :
    Precision.Chart.product T t M (M.restrict x) ≤
      2^(T.zone \ M).card * Translation.weight T t x := by
  let w := fun i => Precision.Chart.price T t i (x i)
  have hp (i : Site) : 0 ≤ w i := le_trans (by norm_num) (h.half ht i (x i)).1
  have hv (V : Finset Site) : Precision.Chart.product T t V (V.restrict x) = ∏ i ∈ V, w i :=
    prod_attach V w
  rw [Precision.Chart.weight_eq (h.positive ht) Subset.rfl,hv,hv,← prod_sdiff hM,← mul_assoc]
  refine le_mul_of_one_le_left (prod_nonneg fun i _ => hp i) ?_
  rw [← prod_const,← prod_mul_distrib]
  exact one_le_prod₀ fun i _ => by
    have hh : 1/2 ≤ w i := (h.half ht i (x i)).1
    linarith only [hh]

theorem subset_price (h : T.Disk δ K) (ht : |t| < δ) (hM : M ⊆ T.zone) :
    ∑ x, entries T.base M x * Precision.Chart.product T t M x ≤
      2^(T.zone \ M).card * (T.partition t).re := by
  have he := expect_word (V := M) (f := fun x => Precision.Chart.product T t M (M.restrict x))
    (F := Precision.Chart.product T t M) (fun _ => rfl) T.base
  rw [Meet.Mixing.mean] at he
  rw [← he,← full_pressure (h.positive ht),Complex.ofReal_re,expect,expect,← integral_const_mul]
  have hi : Integrable (Translation.weight T t) T.base.toMeasure :=
    Carrier.Spin.word_integrable (Translation.weight_support T t) _
  refine integral_mono_of_nonneg (.of_forall fun x => prod_nonneg fun i _ =>
      ((h.positive ht) i.val (hM i.property) _).2.le)
    (hi.const_mul _) (.of_forall (product_le h ht hM))

theorem restore (h : T.Disk δ K) (ht : |t| < δ) (hM : M ⊆ T.zone)
    (hB : 0 ≤ B) {f : (↥M → Word A m) → ℝ}
    (hf : ∀ x, |f x| ≤ B * entries T.base M x) :
    |(∑ x, f x * Precision.Chart.product T t M x) / (T.partition t).re| ≤
      B * 2^(T.zone \ M).card := by
  rw [abs_div,abs_of_pos (positive (h.positive ht)),div_le_iff₀ (positive (h.positive ht))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh := mul_le_mul_of_nonneg_left (subset_price h ht hM) hB
  rw [mul_sum,← mul_assoc] at hh
  refine (sum_le_sum ?_).trans hh
  intro x _
  have hp : 0 ≤ Precision.Chart.product T t M x := prod_nonneg fun i _ =>
    ((h.positive ht) i.val (hM i.property) _).2.le
  rw [abs_mul,abs_of_nonneg hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact
end
