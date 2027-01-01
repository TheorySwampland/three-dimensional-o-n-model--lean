module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Unmarked

/-! The same width transfer for the two actual initial sectors, including the larger position register and its restriction to valid words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

open Precision.Seed (Bare Mark valid mark reduce restrict measurable_restrict)
open Acceleration.Start (Token chart tag)
open Precision.Seed.Bare (track)

variable {u r : ℝ} (I : Bare F u r X η θ B)

def marked : Record F (Mark F u r X) η θ B X where
  graph w := w.2.val
  measured := measurable_subtypeVal.comp measurable_snd
  used w := w.1.card
  run := I.visit
  one := I.one
  room := I.room
  test := I.test_visit
  support := I.visit_mem
  cost := I.visit_bound

theorem marked_operation (n : ℕ) : (marked I).operation n = I.operation n := rfl

theorem marked_closed (h : I.Natural) : (marked I).closed := by
  intro a b ha hab hb i w f g he
  have hh := congrArg (fun m => N.eval _ m f) (h.visit I ha hab hb i w)
  simp only [Bare.reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul] at hh
  refine Eq.trans ?_ hh
  exact congrArg _ (Table.ext fun y => by rw [N.pull_apply]; exact (he y).symm)

theorem unmarked_closed (h : I.Natural) (hl : I.Located) :
    (tokens I.unmarked).closed := by
  intro a b ha hab hb i w f g he
  have H := marked_closed I h a b ha hab hb i (mark w)
    (N.pre restrict measurable_restrict f)
  let G := N.pull id (fun y : Mark F u r X => damp F (b.val-a.val) y.2.val)
    measurable_id ((Acceleration.Start.measurable_damp _ _).comp
      (measurable_subtypeVal.comp measurable_snd)) zero_le_one
    (fun _ => Acceleration.Start.damp_bound _ (sub_nonneg.mpr hab) _)
    (N.pre restrict measurable_restrict f)
  specialize H G (by intro y; unfold G; rw [N.pull_apply]; rfl)
  refine Eq.trans ?_ H
  change N.eval _ (I.visit b i (mark w)) (N.pre restrict measurable_restrict g) =
    N.eval _ (I.visit b i (mark w)) G
  rw [Bare.visit,← sub_eq_zero,← map_sub,N.eval_reindex]
  apply hl
  intro z hz
  rw [N.pre_apply]
  let x := track (tag w) z
  change N.pre restrict measurable_restrict g x - G x = 0
  unfold G
  rw [N.pull_apply,id_eq,N.pre_apply,N.pre_apply]
  have hx : (chart (restrict x)).val = x.2.val := by
    exact congrArg (fun y : Mark F u r X => y.2.val) (Precision.Seed.mark_restrict x hz)
  specialize he (restrict x)
  change damp F (b.val-a.val) (chart (restrict x)).val * _ = _ at he
  rw [hx] at he
  exact sub_eq_zero.mpr he.symm

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
