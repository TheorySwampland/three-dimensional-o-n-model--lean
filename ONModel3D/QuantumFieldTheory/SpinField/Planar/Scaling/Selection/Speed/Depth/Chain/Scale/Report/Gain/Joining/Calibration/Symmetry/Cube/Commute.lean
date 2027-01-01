module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Advance

/-! The marked shell in a radial step has no internal sign and is
centred at the origin. The signed action commutes with every step
as an identity of graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Slot (Local Mass Room point armLabel scale shrinkBy)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Orbit (polarity)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (g : Group3) (h : Room F u η γ) (n : ℕ)

theorem ring_fix : family g (old F n) = old F n := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change Sum.inr (point_linear g.1 0,scale F (n+1),n) =
      (Sum.inr (0,scale F (n+1),n) : Item)
    rw [map_zero]

theorem turn_arm (w : Local F u) :
    turn g (armLabel h.fit h.upper h.lower n w) =
      armLabel h.fit h.upper h.lower n (turn g w) := by
  apply Subtype.ext
  change family g (join (old F n) (shrinkBy (scale F (n+1)) w.val)) =
    join (old F n) (shrinkBy (scale F (n+1)) (family g w.val))
  rw [family_join,ring_fix]
  refine congrArg (join (old F n)) (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
  change item g (Item.scale (scale F (n+1)) (w.val.2 i)) =
    Item.scale (scale F (n+1)) (item g (w.val.2 i))
  cases w.val.2 i <;> simp only [item,Item.scale,Sum.map_inl,Sum.map_inr,map_smul]

theorem sign_arm (w : Local F u) :
    polarity g.2 (armLabel h.fit h.upper h.lower n w).val = polarity g.2 w.val := by
  have hz : polarity g.2 (old F n) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  change polarity g.2 (join (old F n) (shrinkBy (scale F (n+1)) w.val)) = _
  rw [polarity_join,hz,one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  let a (x : Item) := if x.marks = 0 then g.2.sign x.pin.2.2 else 1
  change a (Item.scale _ (w.val.2 i)) = a (w.val.2 i)
  cases w.val.2 i <;> rfl

theorem push_advance (x : Mass F u) : push g (h.advance n x) = h.advance n (push g x) := by
  apply N.ext
  intro f
  have ha : Initial.Tested (fun z => N.eval _ (push g (h.advance n z)) f) :=
    Initial.Normal.advance h n (pull g f)
  have hb : Initial.Tested (fun z => N.eval _ (h.advance n (push g z)) f) :=
    tested_push g (Initial.Normal.advance h n f)
  refine congrFun (ha.ext_point η hb fun w => ?_) x
  rw [h.advance_point,(push g).map_smul,push_point,push_point,(h.advance n).map_smul,h.advance_point,
    turn_arm g h n,sign_arm g h n,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
