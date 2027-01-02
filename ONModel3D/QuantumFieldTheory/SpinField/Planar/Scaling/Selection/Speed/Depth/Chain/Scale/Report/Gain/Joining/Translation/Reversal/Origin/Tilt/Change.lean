module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Display
import Mathlib.Tactic.Ring

/-! The alternating difference over any set of letters is the valuation of the actual changed rows there, including the joint output of the private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Translation (Tilt Positive)
open Precision.Chart (represents valuation exposed)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ K δ : ℝ}
    {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (q : ∀ i, Word A m → E i)
    (L : Word A m → Law A) (G : ∀ i, A → E i)

def altered (X : Finset (↥V)) (i : ↥V) (c : A) :=
  if i ∈ X then G i c - Precision.Chart.raw q (fun _ _ => 1) L i c else G i c

variable (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T τ V x)
    (hr : represents O L q (fun i => Precision.Chart.price T τ i.val) G)

include hr in
omit [Nonempty A] [MeasurableSingletonClass A] in
theorem altered_represents (X : Finset (↥V)) :
    represents O L q (blend T τ X (fun i w => Precision.Chart.price T τ i.val w - 1))
      (altered q L G X) := by
  intro z i c
  by_cases hi : i ∈ X
  · simp only [altered,hi,ite_true,blend,map_sub,Precision.Chart.raw,map_sum,map_smul,smul_eq_mul]
    rw [hr z i c,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    ring
  simpa only [altered,hi,ite_false,blend] using hr z i c

include hq hr in
omit [Nonempty A] [MeasurableSingletonClass A] in
theorem altered_value (X : Finset (↥V)) (g : (↥V → A) → ℝ) :
    valuation O (altered q L G X) g =
      difference (factor T τ V) (exposed T τ V)
        (fun x => (Law.array fun i => L (x i)).mean g) Xᶜ X := by
  rw [valuation,Precision.Chart.paired_value O L q _ _ (altered_represents O q L G hr X),
    difference_eq _ _ _ (disjoint_compl_left (a := X))]
  refine sum_congr rfl fun x _ => ?_
  rw [hq,blend_product]
  simp only [factor]
  ring

include hq hr in
theorem altered_bound (h : T.Disk δ K) (ht : |τ| < δ)
    (X : Finset (↥V)) {B : ℝ} {g : (↥V → A) → ℝ} (hg : ∀ x, |g x| ≤ B) :
    |valuation O (altered q L G X) g / valuation O G (fun _ => 1)| ≤
      B * (2 * (K*|τ|))^X.card := by
  have hp := h.positive ht
  rw [altered_value O q L G hq hr X,Precision.Chart.valuation_one O L q G hp hr hq]
  have hu : Reflect.Readout.expect T.base (Translation.weight T τ) = (T.partition τ).re := by
    rw [← Shield.Frontier.Letter.Physical.TreeLaw.full_pressure hp,Complex.ofReal_re]
  rw [hu]
  exact mixed h ht X (fun x => (Law.array fun i => L (x i)).abs_mean_bound hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
