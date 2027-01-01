module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Tested

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Row

/-! Transport an exterior reading through the actual signed push. Testedness on the normal input space extends the equality from local atoms. -/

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
open scoped Classical

namespace Price

variable {κ : Type} [Fintype κ] {F : Frame κ} {u γ a : ℝ} {η : Wide}
    {h : Room F u η γ} {o : F.Tables} (t : Stamp h a o (F.slice o η.width))
    {O : Flow.Family}

open Calibration.Symmetry
open Calibration.High (atom)
open Selection.Network.Flow.Joint.Change (exterior exterior_apply)
variable (p : Slot.Placement F u) (b : Mark.Book κ) (he : F.ends = b.ends)
local notation "R" => exterior F h o (F.slice o η.width)

open Selection.Network.Eliminate (low bandTurn)
open Coordinate (chart)
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ P : ℝ} (sp : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (hc : Mark.Group.Band.Covariant sp e (b.rear ℝ Frame.unit))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
local notation "ρ" => bandTurn sp.system sp.orthogonal

include t p he hc hp

theorem covector_atom (g : Group3) (w : Local F u) (i : κ) :
    R (atom a η w) i = ∑ l, ⟪e l,ρ g (e i)⟫ * R (push g (atom a η w)) l := by
  rw [← visit_rotated t p b he hp,hc g,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,atom_push,map_smul,
    Pi.smul_apply,smul_eq_mul,visit_plain t p b he,mul_left_comm]

theorem covector (g : Group3) (x : Mass F u) (i : κ) :
    R x i = ∑ l, ⟪e l,ρ g (e i)⟫ * R (push g x) l := by
  let rhs : (κ → ℝ) →L[ℝ] ℝ := ∑ l, ⟪e l,ρ g (e i)⟫ • ContinuousLinearMap.proj l
  have hP (v : κ → ℝ) : rhs v = ∑ l, ⟪e l,ρ g (e i)⟫ * v l := by
    unfold rhs
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun l _ => rfl
  rw [← hP]
  have ht := Calibration.High.Interpret.tested_exterior h o (F.slice o η.width)
  refine congrFun ((ht (ContinuousLinearMap.proj i)).ext_point η (Cube.tested_push g (ht rhs)) ?_) x
  intro w
  have hv := covector_atom t p b he sp e hc hp g w i
  rw [← hP,atom,map_smul,map_smul,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero t.positive.ne')) hv

omit t p he hc hp

omit [Fintype κ] in
include p in
theorem same_row {x y : Mass F u} (hx : Same h o x y) :
    R x = R y := by
  funext i
  rw [exterior_apply,exterior_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * _) (hx _ (Cover.of_remote (Mark.Book.top_remote h.fit p j) h.upper))

include t p he hc hp in
theorem outer_row {x : Mass F u} (hx : ∀ g, Same h o (push g x) x)
    (g : Group3) : rotate sp e g (R x) = R x := by
  let y := (chart e).symm (R x)
  have hh (i : κ) : ⟪e i,y⟫ = R x i := by
    rw [← Coordinate.component]
    exact congrFun ((chart e).apply_symm_apply _) i
  have hy : y.val ∈ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed
      sp.system sp.orthogonal := by
    apply Mark.Group.Band.fixed_of_components sp e
    intro k i
    rw [← e.sum_inner_mul_inner,hh,covector t p b he sp e hc hp k x i,same_row p (hx k)]
    exact Finset.sum_congr rfl fun j _ => by rw [hh,real_inner_comm]
  have hg : ρ g y = y := Subtype.ext (hy g)
  rw [rotate_apply,hg]
  exact (chart e).apply_symm_apply _

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
