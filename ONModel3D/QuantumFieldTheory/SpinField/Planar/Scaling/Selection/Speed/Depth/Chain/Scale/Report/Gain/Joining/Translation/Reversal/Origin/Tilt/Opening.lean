module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Sweep
import Mathlib.Tactic.Positivity

/-! Use the microscopic trial unchanged for all cuts of the exterior. A signed insertion on the displayed table can be opened one site at a time before dividing by the full partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Reference MeasureTheory
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Precision.Chart (exposed)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ K δ : ℝ}
    {q : (↥V → Word A m) → ℝ}

theorem partial_pos (h : T.Disk δ K) (ht : |τ| < δ) (V : Finset Site)
    (X : Finset (↥V)) :
    0 < read (factor T τ V) (exposed T τ V) X := by
  have hp := h.positive ht
  exact mass_pos (a := factor T τ V) (fun i x => (h.half ht i.val (x i)).1) (exposed_nonneg hp)
    ((positive hp).trans_eq (full hp V).symm) X

set_option maxHeartbeats 850000 in
theorem signed (h : T.Disk δ K) (ht : |τ| < δ) (X : Finset (↥V))
    (d : ↥V → ℝ) {B : ↥V → ℝ}
    (hb : ∀ i ∈ Xᶜ, ∀ U, Beyond d Xᶜ i U →
      |response (factor T τ V) (exposed T τ V) q i U| ≤ B i) :
    |read (factor T τ V) q Xᶜ / (T.partition τ).re| ≤
      (|ratio (factor T τ V) (exposed T τ V) q ∅| +
        2 * ∑ i ∈ Xᶜ, B i) * 2^X.card := by
  have hp := h.positive ht
  have he := sweep_bound (a := factor T τ V) (q := q) (fun i x => (h.half ht i.val (x i)).1)
    (exposed_nonneg hp) (partial_pos h ht V) d hb
  have hq := abs_sub_le (ratio (factor T τ V) (exposed T τ V) q Xᶜ)
    (ratio (factor T τ V) (exposed T τ V) q ∅) 0
  rw [sub_zero,sub_zero,add_comm] at hq
  have hh := hq.trans (add_le_add le_rfl he)
  have hl := local_read (T := T) (V := V) h ht X zero_le_one
    (g := fun _ => 1) (fun _ => abs_one.le)
  simp only [mul_one,one_mul] at hl
  convert mul_le_mul hh hl (abs_nonneg _) ((abs_nonneg _).trans hh) using 1
  rw [← abs_mul,ratio,div_mul_div_cancel₀ (partial_pos h ht V _).ne']

variable {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem graph (T : Tilt (Word A m)) (τ : ℝ) (U : Finset (↥V))
    (O : ContinuousMultilinearMap ℝ E ℝ) (Y : ∀ i, Word A m → E i) :
    read (factor T τ V) (fun x => O (fun i => Y i (x i))) U =
      O (fun i => ∑ w, (if i ∈ U then Precision.Chart.price T τ i.val w else 1) • Y i w) := by
  rw [Precision.Chart.graph_sum (J := fun _ => Word A m) O Y
    (fun i w => if i ∈ U then Precision.Chart.price T τ i.val w else 1)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm,← prod_filter]
  simp only [filter_mem_eq_inter,univ_inter,factor]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
