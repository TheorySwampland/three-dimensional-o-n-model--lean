module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Trial
import Mathlib.Tactic.Ring

/-! Expose the microscopic chart with arbitrary signed replacements on the chosen positions. All other factors are the weights of the given trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Reference
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Precision.Chart (exposed)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ K δ : ℝ}
    {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (q : ∀ i, Word A m → E i)

def blend (T : Tilt (Word A m)) (τ : ℝ) (X : Finset (↥V))
    (g : ↥V → Word A m → ℝ) (i : ↥V) (w : Word A m) :=
  if i ∈ X then g i w else Precision.Chart.price T τ i.val w

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem blend_product (T : Tilt (Word A m)) (τ : ℝ) (X : Finset (↥V))
    (g : ↥V → Word A m → ℝ) (x : ↥V → Word A m) :
    (∏ i, blend T τ X g i (x i)) =
      (∏ i ∈ X, g i (x i)) * ∏ i ∈ Xᶜ, factor T τ V i x := by
  rw [← prod_mul_prod_compl X]
  congr 1
  · exact prod_congr rfl fun i hi => ite_eq_left hi
  exact prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)

variable (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T τ V x)

include hq in
omit [Nonempty A] [MeasurableSingletonClass A] in
theorem display (X : Finset (↥V)) (g : ↥V → Word A m → ℝ) :
    O (fun i => ∑ w, blend T τ X g i w • q i w) =
      read (factor T τ V) (fun x => exposed T τ V x * ∏ i ∈ X, g i (x i)) Xᶜ := by
  rw [Precision.Chart.graph_sum (J := fun _ => Word A m) O q (blend T τ X g)]
  refine sum_congr rfl fun x _ => ?_
  rw [hq,blend_product]
  ring

include hq in
theorem display_bound (h : T.Disk δ K) (ht : |τ| < δ)
    (X : Finset (↥V)) (g : ↥V → Word A m → ℝ) (B : ↥V → ℝ)
    (hB : ∀ i ∈ X, 0 ≤ B i) (hg : ∀ i ∈ X, ∀ w, |g i w| ≤ B i) :
    |O (fun i => ∑ w, blend T τ X g i w • q i w) / (T.partition τ).re| ≤
      (∏ i ∈ X, B i) * 2^X.card := by
  rw [display O q hq]
  refine local_read h ht X (prod_nonneg hB) fun x => ?_
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hg i hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
