module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern

import Mathlib.Tactic.Ring

/-! A plain exterior word transforms by the signed product of its letters. Sphere reflection has already been included in the printed outer pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Room Mass Local)
open Recovery.Letter.Restart.Symmetry (Group3 point)
open Calibration.High.Interpret (Stamp)
open Calibration.Symmetry.Cube (family item push Same Cover Preserves probe probe_push)
open Selection.Network.Flow.Mark.Orbit (polarity)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

namespace Price

variable {κ : Type} [Fintype κ] {F : Frame κ} {u γ a : ℝ} {η : Wide}
    {h : Room F u η γ} {o : F.Tables} (t : Stamp h a o (F.slice o η.width))
    {O : Flow.Family}

omit [Fintype κ] in
theorem plain_turn (g : Group3) (hp : Plain O) : Plain (family g O) :=
  fun i => (Calibration.Symmetry.Cube.marks g (O.2 i)).trans (hp i)

omit [Fintype κ] in
theorem action_plain (g : Group3) (hp : Plain O) :
    Mark.Group.action ℝ g (Mark.word ℝ O) = polarity g.2 O • Mark.word ℝ (family g O) := by
  rw [Mark.word,map_prod,polarity,Mark.word]
  change _ = _ • ∏ i : Fin O.1, Mark.token ℝ (item g (O.2 i)).pin
  rw [← Finset.prod_smul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (hp i),Mark.Group.action_token]
  change Mark.Group.letter ℝ g (O.2 i).pin =
    g.2.sign (O.2 i).pin.2.2 • Mark.token ℝ (item g (O.2 i)).pin
  have hi := hp i
  generalize O.2 i = w at hi ⊢
  cases w with
  | inl w => rfl
  | inr w => simp [Item.marks] at hi

theorem socket_read (ho : Mark.Book.Remote F O) (hp : Plain O) (w : Local F u) :
    probe h o O (Calibration.High.atom a η w) = t.L (Mark.word ℝ O * t.state w) := by
  have h₁ := t.socket ho (t.b.socket_plain t.L t.D h.fit ho hp) w
  have hn : count O.2 = 0 := Finset.sum_eq_zero fun _ _ => hp _
  rw [hn,pow_zero,one_mul] at h₁
  exact h₁

open Calibration.Symmetry
open Calibration.High (atom)
open Selection.Network.Flow.Joint.Change (exterior exterior_apply)
variable (p : Slot.Placement F u) (b : Mark.Book κ) (he : F.ends = b.ends)
local notation "R" => exterior F h o (F.slice o η.width)

def visit (w : Local F u) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  t.L.comp (LinearMap.mulRight ℝ (t.state w))

omit [Fintype κ] in
theorem atom_push (g : Group3) (w : Local F u) :
    push g (atom a η w) = polarity g.2 w.val • atom a η (Cube.turn g w) := by
  rw [atom,map_smul,Cube.push_point,atom,smul_comm]
  simp only [count,Cube.turn,family,Function.comp_apply,Cube.marks]
  rfl

include he p in
theorem visit_plain (w : Local F u) (i : κ) :
    visit t w (b.rear ℝ Frame.unit i) = R (atom a η w) i := by
  rw [t.gather p]
  exact Mark.Book.rear_unit t.L he i _

include he p in
theorem visit_rotated (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (g : Group3) (w : Local F u) (i : κ) :
    polarity g.2 w.val * visit t (Cube.turn g w)
      (Mark.Group.action ℝ g (b.rear ℝ Frame.unit i)) = R (atom a η w) i := by
  rw [b.rear_eq,← he,map_sum,map_sum,Finset.mul_sum,exterior_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := Mark.Book.top_remote h.fit p j
  have ht := F.topWord_plain j Frame.unit.2
  have ha := probe_push h o hp g (Cover.of_remote hj h.upper) (atom a η w)
  rw [atom_push,map_smul,smul_eq_mul,socket_read t (Cube.remote g hj) (plain_turn g ht)] at ha
  change _ * visit t _ (Mark.Group.action ℝ g (_ • Mark.word ℝ (F.topWord j Frame.unit.2))) =
    probe h o (F.topWord j Frame.unit.2) (atom a η w) * _
  rw [ha,map_smul,action_plain g ht,map_smul,map_smul,Algebra.algebraMap_self,
    RingHom.id_apply,smul_eq_mul,smul_eq_mul]
  change _ * (_ * (_ * t.L (_ * t.state _))) = _
  ring

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
