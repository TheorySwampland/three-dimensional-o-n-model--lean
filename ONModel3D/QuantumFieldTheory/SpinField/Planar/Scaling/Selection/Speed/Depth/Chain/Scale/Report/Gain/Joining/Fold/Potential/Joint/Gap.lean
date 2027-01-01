module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Factor

/-! The two posterior conditionals on the same exterior differ only by the two changes of density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k d : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {A B E H M N P : ℝ} (g : X → Direction)

set_option maxHeartbeats 700000


theorem gap (h : Independent K c f)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w) :
    (fun y => conditional q.mass c V (coarse p K W g f) y -
      conditional q.mass c V (reverseStep p K W (fine K g f)) y) ∘
        (Prod.snd : X × Y → Y) =
      fun z => liftedCost p K c W V L (product g f) z -
        liftedCost p K c W V L (fine K g f ∘ Prod.fst) z := by
  change (conditional q.mass c V (coarse p K W g f) ∘ (Prod.snd : X × Y → Y)) -
    (conditional q.mass c V (reverseStep p K W (fine K g f)) ∘ Prod.snd) = _
  rw [← conditional_pull hq c V (coarse p K W g f),
    ← conditional_pull hq c V (reverseStep p K W (fine K g f))]
  rw [← pull_factor,← reverse_lift]
  funext z
  have ho (t v : X × Y) (he : t.2 = v.2) : c t.2 = c v.2 := congrArg c he
  have hf := change_weight (joint_positive p K) (e := Prod.snd) (c := c ∘ Prod.snd) ho
    (W := W ∘ Prod.fst) (V := V ∘ Prod.snd) (fun z => hw z.1) (fun z => hv z.2) hl (product g f) z
  have hg := change_weight (joint_positive p K) (e := Prod.snd) (c := c ∘ Prod.snd) ho
    (W := W ∘ Prod.fst) (V := V ∘ Prod.snd) (fun z => hw z.1) (fun z => hv z.2) hl
    (fine K g f ∘ Prod.fst) z
  rw [ignored p K g h W] at hf
  exact (congrArg₂ (· - ·) hf hg).trans (add_sub_add_left_eq_sub ..)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
