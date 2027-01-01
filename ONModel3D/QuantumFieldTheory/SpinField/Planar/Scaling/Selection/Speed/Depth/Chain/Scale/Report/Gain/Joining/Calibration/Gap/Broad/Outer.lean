module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector

/-! Undo every compression except the moving root. This formulation
also covers the initial stage with an arbitrary variation at the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Release
open Symmetry.Cube (probe Cover)
open Network Network.Flow Finset Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (Open)
open Report (tile)
open Slot (Mass Room)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {m M N n a : ℕ} {η : Wide}
    (Y : Fan F m M N n u)

local notation "E" => Mass F u

def Interior (Y : Fan F m M N n u) :=
  ∀ i, Y.depth i ≠ 0 → ‖Y.x i‖ + (tile F m (Y.depth i)).val < u

theorem raw_open (ha : a ≤ M) (hn : a ≠ 0) (hσ : Y.b.fraction + u ≤ 1)
    (hr : ‖Y.x Y.k‖ + (tile F m M).val < u) :
    Open (Y.raw ha) (Y.slot (Y.future a)) := by
  refine ⟨?_,(Y.raw_open ha hn hσ hr.le).apart⟩
  rw [Y.raw_scale,Y.index_slot,ite_eq_left rfl]
  change ‖(Y.stage ha).center _‖ + _ < u
  rw [Y.stage_center,Y.index_slot]
  exact lt_of_le_of_lt (add_le_add le_rfl (Y.b.mono ha)) hr

theorem release (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : Y.Clear) (hI : Interior Y) (ha : a ≤ M) (V W : Fin n → E)
    (hz : ∀ i, Y.depth i = 0 → V i = W i)
    (hr : ∀ i, Y.depth i ≠ 0 → Release.Same h o (Y.depth i) (V i) (W i)) (z : E) :
    Y.observe η h.fit.one (probe h o O) V a z =
      Symmetry.Cube.read h o (Y.raw ha) O (update W Y.k z ∘ Y.index (Y.future a)) := by
  rw [← Y.read_update,Y.read_phase _ _ _ _ ha]
  refine release_all h o hO hi (Y.stage ha) (Y.remove a)
    (update V Y.k z ∘ Y.index (Y.future a)) _ Y.pos.le ?_
  intro i
  by_cases ht : Y.index (Y.future a) i = Y.k
  · left; simp [Fan.remove,ht]
  have he : Y.remove a i = Y.depth (Y.index (Y.future a) i) := ite_eq_right ht
  simp only [comp_apply,update_of_ne ht,he]
  by_cases hu : Y.depth (Y.index (Y.future a) i) = 0
  · exact Or.inl ⟨hu,hz _ hu⟩
  refine Or.inr ⟨⟨?_,(Y.stage_open hc ha i (he.symm ▸ hu)).apart⟩,hr _ hu⟩
  rw [Y.stage_center,Y.stage_scale,Fan.level,ite_eq_right ht]
  exact hI _ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
