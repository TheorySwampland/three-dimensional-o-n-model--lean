module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Response

/-! Intertwine the positive part of the radial equation with a change of
width, without changing the dilation or the number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Network Network.Flow
open Slot (Mass Room Line Local)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η θ : Wide} (hw : η.val ≤ θ.val)
    (h : Room F u η γ) (q : Room F u θ γ)

local notation "E" => Mass F u
local notation "R" => reprice (F := F) (le_refl u) hw

theorem advance (n : ℕ) (x : E) :
    h.advance n (R x) = R (q.advance n x) := by
  apply N.ext
  intro L
  have hl : Initial.Tested (fun z => N.eval _ (h.advance n (R z)) L) := by
    obtain ⟨V,hV⟩ := Initial.Normal.advance h n L
    obtain ⟨W,hW⟩ := reprice_tested (F := F) (le_refl u) hw V
    exact ⟨W,fun z => (hV _).trans (hW z)⟩
  have hr : Initial.Tested (fun z => N.eval _ (R (q.advance n z)) L) := by
    obtain ⟨V,hV⟩ := reprice_tested (F := F) (le_refl u) hw L
    obtain ⟨W,hW⟩ := Initial.Normal.advance q n V
    exact ⟨W,fun z => (hV _).trans (hW z)⟩
  refine congrFun (hl.ext_point θ hr fun w => ?_) x
  rw [reprice_point,h.advance_point,q.advance_point,map_smul (R),reprice_point]
  rfl

local notation "L" => Line.move 0 R

theorem positive (a : ℝ) (x : Line E) : (a • h.positive) (L x) = L ((a • q.positive) x) := by
  rw [_root_.smul_apply,_root_.smul_apply,map_smul]
  refine congrArg (a • ·) ?_
  have hv := (ContinuousLinearMap.apply ℝ (Line E) (L x)).hasSum h.summable.hasSum
  have hu := (L).hasSum ((ContinuousLinearMap.apply ℝ (Line E) x).hasSum q.summable.hasSum)
  refine hv.unique (hu.congr_fun fun n => ?_)
  apply BoundedContinuousFunction.ext
  intro j
  change Line.move ((n:ℤ)+1) (h.advance n) (L x) j =
    L (Line.move ((n:ℤ)+1) (q.advance n) x) j
  rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero,Line.move_apply]
  exact advance hw h q n _

theorem column [Fintype κ] (p : Slot.Placement F u) (x : κ → ℝ) :
    R (p.column θ x) = p.column η x := by
  rw [p.column_apply,p.column_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,reprice_point]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
