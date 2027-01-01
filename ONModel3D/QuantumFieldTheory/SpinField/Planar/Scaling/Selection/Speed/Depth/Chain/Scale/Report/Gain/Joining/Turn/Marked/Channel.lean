module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Tag

/-! Use the full-support token for a single raw kernel entry. The separately tracked labels can be proper subsets even when every site carries a stationary graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

variable {μ : N (Mark F u r X)} {ν : N (Mark F u r Y)}

theorem visit (h : Seed.Moves g D E) (e : X.image (site g.1) = Y)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (i : ℕ) (x : Mark F u r X) (y : Mark F u r Y) (hx : Match g x y)
    (f : Table.Map (Mark F u r X)) (v : Table.Map (Mark F u r Y)) (hv : Dual a g f v) :
    Slot.price F a.val x.2.val * N.eval _ (D.visit a i x) f =
    polarity g.2 x.2.val * (Slot.price F a.val y.2.val * N.eval _ (E.visit a i y) v) := by
  rw [Bare.visit,Bare.visit,N.eval_reindex,N.eval_reindex]
  have hw : Seed.Match g (entry (Subset.refl X) x.2) (entry (Subset.refl Y) y.2) := ⟨e,hx.2⟩
  refine h a ha hb i _ _ hw _ _ ?_
  intro p q _ _ ht hn
  simp only [N.pre_apply]
  exact hv _ _ (transfer e hx ht hn)

theorem pass (D : Bare F u r X η θ B) (E : Bare F u r Y η θ B)
    (hk : k < n) (h : Related (width D.room n k) g μ ν) :
    Related (width D.room n (k+1)) g (D.pass n μ) (E.pass n ν) := by
  intro f v hv
  rw [Bare.pass,Bare.pass,N.eval_push,N.eval_push]
  refine h _ _ fun x y he => ?_
  rw [N.pull_apply,N.pull_apply,id_eq,id_eq,← mul_assoc,price_damp,← width_step D.room hk,
    ← mul_assoc (Slot.price ..),price_damp,← width_step D.room hk]
  exact hv _ _ he

theorem channel (h : Seed.Moves g D E) (e : X.image (site g.1) = Y)
    (hx : X.card ≤ n) (hy : Y.card ≤ n) (hk : k < n) (i : ℕ)
    (hh : Related (width D.room n k) g μ ν) :
    Related (width D.room n (k+1)) g
      ((D.channel hx hk i).push μ) ((E.channel hy hk i).push ν) := by
  intro f v hv
  rw [Channel.push_eval,Channel.push_eval]
  refine hh _ _ fun x y he => ?_
  let a := width D.room n (k+1)
  let d := (θ.val-η.val)/n
  change Slot.price F (width D.room n k).val x.2.val *
      N.eval _ (damp F d x.2.val • D.visit a i x) f =
    polarity g.2 x.2.val * (Slot.price F (width D.room n k).val y.2.val *
      N.eval _ (damp F d y.2.val • E.visit a i y) v)
  have ht := visit h e (width_lower ..) (width_upper ..) i x y he f v hv
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ht ⊢
  rw [← mul_assoc,price_damp,← mul_assoc (Slot.price ..),price_damp]
  simp only [width_step D.room hk] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
