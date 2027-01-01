module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Coin

/-! The price at the next width absorbs exactly the two damping
factors from the reverse step. The token comparison is preserved
by both the relaxation and the marked insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

variable {μ : N (Token F u r X)} {ν : N (Token F u r Y)}

theorem related_pass (D : Insertion F u r X η θ B) (E : Insertion F u r Y η θ B)
    (hk : k < n) (h : Related (width D.room n k) g μ ν) :
    Related (width D.room n (k+1)) g (D.pass n μ) (E.pass n ν) := by
  intro f v hv
  rw [Insertion.pass,Insertion.pass,N.eval_push,N.eval_push]
  refine h _ _ fun x y he => ?_
  rw [N.pull_apply,N.pull_apply,id_eq,id_eq,← mul_assoc,price_damp,← width_step D.room hk,
    ← mul_assoc (Slot.price ..),price_damp,← width_step D.room hk]
  exact hv _ _ he

theorem Rotates.channel (h : Rotates g D E) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hk : k < n) (i : ℕ) (hh : Related (width D.room n k) g μ ν) :
    Related (width D.room n (k+1)) g
      ((D.channel hx hk i).push μ) ((E.channel hy hk i).push ν) := by
  intro f v hv
  rw [Channel.push_eval,Channel.push_eval]
  refine hh _ _ fun x y he => ?_
  let a := width D.room n (k+1)
  let d := (θ.val-η.val)/n
  change Slot.price F (width D.room n k).val (chart x).val *
      N.eval _ (damp F d (chart x).val • D.run a i x) f =
    polarity g.2 (chart x).val * (Slot.price F (width D.room n k).val (chart y).val *
      N.eval _ (damp F d (chart y).val • E.run a i y) v)
  have ht := h a (width_lower ..) (width_upper ..) i x y he f v hv
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ht ⊢
  rw [← mul_assoc,price_damp,← mul_assoc (Slot.price ..),price_damp,← mul_assoc]
  simp only [a,width_step D.room hk] at ht
  exact ht

theorem paired_drop {b : Wide} {x : Support.Space F u r X} {y : Support.Space F u r Y}
    (hb : a.val ≤ b.val) (h : Paired b g x y) :
    Paired a g (drop F u r X hb x) (drop F u r Y hb y) := by
  refine paired_iff.mpr ?_
  intro f v hv
  rw [drop,drop,N.eval_push,N.eval_push]
  refine paired_iff.mp h _ _ fun p q he => ?_
  simp only [N.pull_apply,id_eq,← mul_assoc (Slot.price ..),price_damp,sub_sub_cancel]
  exact hv p q he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
