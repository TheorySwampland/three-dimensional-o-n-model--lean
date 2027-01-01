module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Scan

/-! Transport the ordinary atom through the compensated radial arm
and translate it in the receiving facet. Both maps preserve normal
testability on the entire input space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Footprint (realize)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass Local)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Network.Eliminate (low)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u τ : ℝ} {t : Spacing} {n m b : ℕ}
    (h : Patch.Link M K τ t n b m) (x : Cell (n*b))

local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))
local notation "parent" => Cell.parent h.pos x
local notation "shift" => Band.shift K parent x
local notation "old" => Unroll.pitch h 0
local notation "new" => h.scale.pitch h.geometry


open Acceleration
open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (marks_shift)

variable {i j : ℕ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "V" => κ → ℝ
local notation "r" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem shifted (q : Point 2) (hq : ‖q‖ ≤ 1/6) (j : ℕ) (w : Local X.F u) :
    Shift.move q (Unroll.direct X j (Calibration.High.atom X.m.a η w)) =
      Calibration.High.atom X.m.a η ⟨Placement.translate q (Slot.arm X.F j w.val),Shift.inside X.h hq w j⟩ := by
  have hl : Shift.label q (Slot.armLabel X.h.fit X.h.upper X.h.lower j w) =
      (⟨Placement.translate q (Slot.arm X.F j w.val),Shift.inside X.h hq w j⟩ : Local X.F u) :=
    Subtype.ext (Shift.label_arm X.h hq w j)
  rw [Unroll.direct_atom,Calibration.High.atom,map_smul,Shift.point_move,hl,Calibration.High.atom]
  have he (v : Flow.Family) : count (Placement.translate q v).2 = count v.2 :=
    Finset.sum_congr rfl fun i _ => marks_shift q (v.2 i)
  rw [he]
  rfl

theorem tested_direct (j : ℕ) (L : Table.Map (Local X.F u)) :
    Tested (fun y => N.eval _ (Unroll.direct X j y) L) := by
  simp only [Unroll.direct,_root_.smul_apply,map_smul,smul_eq_mul]
  exact ((Normal.advance X.h j L).mul _).mul _

theorem tested_shift (q : Point 2) (j : ℕ) (L : Table.Map (Local X.F u)) :
    Tested (fun y => N.eval _ (Shift.move q (Unroll.direct X j y)) L) := by
  simp only [Shift.move,N.eval_reindex]
  exact tested_direct X j _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem tested_climb (L : Table.Map Graph) :
    Tested (fun y => N.eval _ (h.climb x y) L) := by
  simp only [Patch.Link.climb,Arm.direct,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    map_smul,smul_eq_mul,Model.forget,N.eval_reindex,Arm.applyTo,Arm.advance,Model.restrict,
    N.eval_push]
  exact Tested.mul ⟨_,fun _ => rfl⟩ _

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
