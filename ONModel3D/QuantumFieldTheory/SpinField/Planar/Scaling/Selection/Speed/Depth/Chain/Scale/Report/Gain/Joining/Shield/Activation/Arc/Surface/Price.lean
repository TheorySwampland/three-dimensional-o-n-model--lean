module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Label
import Mathlib.Tactic.Ring

/-! Use the full spherical cell set at one resolution. Each graph keeps all of its original charts. Only the exponential loss changes with the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

abbrev Chart (M : Model F) (n : ℕ) := M.Label Atlas.Cell.center (1/(n:ℝ)) (univ : Finset (Atlas.Cell n))

abbrev State (I Z : Type) (M : Model F) (n : ℕ) := Label I Z × Chart M n

def size (F : Frame κ) (s : ℝ) (g : Graph) := Model.extent F g s

theorem size_nonneg (F : Frame κ) (s : ℝ) (g : Graph) : 0 ≤ size F s g := by
  unfold size Model.extent
  exact add_nonneg (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (mul_nonneg (gapRate_pos _).le (Atlas.Gap.nonneg ..))

theorem size_measurable (F : Frame κ) (s : ℝ) : Measurable (size F s) := by
  have hm : Measurable (fun g : Graph => count g.word.2) :=
    (show Measurable (fun w : Flow.Family => count w.2) from
      measurable_family fun _ => measurable_count).comp Graph.measurable_word
  have hn := measurable_length.comp Graph.measurable_word
  exact ((measurable_const.add ((measurable_from_nat (f := fun m => (m:ℝ))).comp hn)).add
    ((measurable_from_nat (f := fun m => (m:ℝ))).comp hm)).add ((Graph.measurable_gap s).const_mul _)

def price (M : Model F) (s : ℝ) (a : Wide) (g : Graph) :=
  M.cost^g.word.1 * M.mark^(count g.word.2) * exp (a.val * size F s g)

theorem price_pos (M : Model F) (s : ℝ) (a : Wide) (g : Graph) :
    0 < price M s a g :=
  mul_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _)) (Real.exp_pos _)

theorem price_loss (h : a.val = M.loss) (s : ℝ) (g : Graph) :
    price M s a g = M.price s g := by
  rw [price,h]
  rfl

theorem price_measurable (M : Model F) (s : ℝ) (a : Wide) :
    Measurable (price M s a) := by
  have he : price M s a = fun g => M.price s g * exp ((a.val-M.loss) * size F s g) := by
    funext g
    rw [price,Model.price,mul_assoc _ (exp _),← Real.exp_add]
    unfold size
    congr 2
    ring
  rw [he]
  exact (M.measurable_price s).mul (((size_measurable F s).const_mul _).exp)

def charge (a : Wide) (w : State I Z M n) := price M (1/(n:ℝ)) a w.2.val

theorem charge_pos (a : Wide) (w : State I Z M n) : 0 < charge a w := price_pos ..

theorem charge_measurable (a : Wide) :
    Measurable (charge (M := M) (I := I) (Z := Z) (n := n) a) :=
  (price_measurable _ _ _).comp (measurable_subtypeVal.comp measurable_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
