module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector

/-! Undo every compression except the moving root. This formulation
also covers the initial stage with an arbitrary variation at the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset Function
open Letter.Period.Magnetic
open Initial.Place (Open reading)
open Report (tile)
open Slot (Mass Room)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {m M N n a : ℕ} {η : Wide}
    (Y : Fan F m M N n u)

local notation "E" => Mass F u

def raw (ha : a ≤ M) := Release.lower (Y.stage ha) (Y.remove a) Y.pos.le univ

theorem raw_scale (ha : a ≤ M) (i : Fin (insert Y.k (Y.future a)).card) :
    ((Y.raw ha).scale i).val =
      (tile F m (if Y.index (Y.future a) i = Y.k then a else 0)).val := by
  change (Release.size _ _ univ i).val = _
  rw [Release.size,ite_eq_left (mem_univ _),spacing_mul,Y.stage_scale,
    Slot.scale_val,level,remove]
  split
  · rw [pow_zero,inv_one,mul_one]
  rw [Report.tile_zero]
  generalize Y.depth _ = b
  have hb := pow_pos F.ratio.property b
  change F.ratio.val^b / _ * _ = _
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hb.ne',one_mul]

theorem raw_open (ha : a ≤ M) (hn : a ≠ 0) (hσ : Y.b.fraction + u ≤ 1)
    (hr : ‖Y.x Y.k‖ + (tile F m M).val ≤ u) :
    Open (Y.raw ha) (Y.slot (Y.future a)) := by
  let i := Y.slot (Y.future a)
  have ho : Open (Y.stage ha) i := Y.opening ha hn hσ hr
  have he : (Y.raw ha).scale i = (Y.stage ha).scale i := by
    apply Subtype.ext
    rw [Y.raw_scale,Y.stage_scale,level,Y.index_slot,ite_eq_left rfl,ite_eq_left rfl]
  constructor
  · rw [he]
    exact ho.inside
  intro j hj
  rw [he]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Release.size_le (Y.stage ha) (Y.remove a) univ j) Y.pos.le)).trans (ho.apart _ hj)

theorem release (h : Room F u η γ) (o : F.Tables) (l : ℕ)
    {O : Family} (hO : Mark.Book.Remote F O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : Y.Clear) (ha : a ≤ M) (V W : Fin n → E)
    (hz : ∀ i, Y.depth i = 0 → V i = W i)
    (hr : ∀ i, Y.depth i ≠ 0 → Release.Same h o (Y.depth i) (V i) (W i)) (z : E) :
    Y.observe η h.fit.one (outer h o l O) V a z =
      reading h o l O (Y.raw ha) (update W Y.k z ∘ Y.index (Y.future a)) := by
  rw [← Y.read_update,Y.read_phase _ _ _ _ ha]
  refine Release.all h o l hO hi (Y.stage ha) (Y.remove a)
    (update V Y.k z ∘ Y.index (Y.future a)) _ Y.pos.le ?_
  intro i
  by_cases ht : Y.index (Y.future a) i = Y.k
  · left; simp [remove,ht]
  have he : Y.remove a i = Y.depth (Y.index (Y.future a) i) := ite_eq_right ht
  simp only [comp_apply,update_of_ne ht,he]
  by_cases hu : Y.depth (Y.index (Y.future a) i) = 0
  · exact Or.inl ⟨hu,hz _ hu⟩
  exact Or.inr ⟨Y.stage_open hc ha i (he.symm ▸ hu),hr _ hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
