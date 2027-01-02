module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Send
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Obligation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Account
import Mathlib.Tactic.NormNum

/-! Use a single advance price for the common pressure algebra at every terminal mesh and test both transported local rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Slot (Local Mass)
open Pressure.Convolution (project)
open Observe (Account)
open QFTInfra.Foundation (Point)
open Quote (fineLoss fineLoss_pos)
open Mixed.Magnetic (mark)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u s U r C A Δ ξ B P ζ : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {t : Mark.Book κ} {η θ : Wide} {hζ : 0 < ζ}
    {p : Grade.Raw l t η C A Δ} {v : Lens.View F c r}

theorem accounts (hP : Covers l t C A Δ ξ P) (hf : Fit F)
    (hg : 16*(boundary F*F.period) ≤ M.guard) (hc : P ≤ M.cost)
    (ha : mark l cold ≤ M.mark) (hl : fineLoss F ξ ≤ M.loss) :
    ∃ B ≥ (1:ℝ), ∀ (p : Grade.Raw l t cold C A Δ) {c : Point 2} {r s : ℝ}
      (v : Lens.View F c r), 0 < s →
      Account p v M s (boundary F) B (fineLoss F ξ) (fineLoss_pos F ξ) := by
  obtain ⟨B,hB,h⟩ := hP
  refine ⟨B,hB,?_⟩
  intro p c r s v hs
  have hr : r ≤ 2 := v.small.trans ((Lens.margin_le _).trans (by norm_num))
  refine ⟨Observe.price p hf (zero_le_one.trans hB) hs _ hl (h M hg hc ha p v hr),?_⟩
  intro R hR
  exact h M hg hc ha p v hR

namespace Priced

variable (h : Priced l θ G b M) (a : Account p v M s U B ζ hζ)

def joint (x y : Mass G b) : ℝ :=
  a.table.pair (project M s (h.send s x)) (project M s (h.send s y))

theorem joint_left (y : Mass G b) : Tested (fun x => h.joint a x y) :=
  h.send_test (Folded.left a.table.table (h.send s y)) _

theorem joint_right (x : Mass G b) : Tested (h.joint a x) :=
  h.send_test (Folded.right a.table.table (h.send s x)) _

theorem joint_point (hU : 0 < U) {x y : Slot.Local G b}
    (hx : Clear G c (margin F U r) x.val) (hy : Clear G c (margin F U r) y.val) :
    h.joint a (Slot.point θ x) (Slot.point θ y) = row p v (margin F U r) (x,y) := by
  have ha := away h.small h.guard h.ratio h.period x v hU hx
  have hb := away h.small h.guard h.ratio h.period y v hU hy
  rw [joint,h.send_point,h.send_point,map_smul,map_smul,map_smul,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,a.point ha hb,row,ite_eq_left (And.intro hx hy),mul_assoc]

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
