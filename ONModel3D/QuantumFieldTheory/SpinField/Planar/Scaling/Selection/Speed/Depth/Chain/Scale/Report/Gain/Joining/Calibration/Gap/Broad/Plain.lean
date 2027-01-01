module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Start

/-! Undo the non-root slots in an initial array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function
open Letter.Period.Magnetic.Report (tile)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n : ℕ} {u v : ℝ}

open Slot (Mass Room)
open Symmetry.Cube (probe Cover)
open Letter.Period.Magnetic.Initial.Place (Invariant)
variable {η : Wide} {γ : ℝ}

namespace Width

variable (w : Width F u v) (Y : Fan F m M N n u) (hm : 1 ≤ M)

local notation "I" => Fin (Finset.card (insert Y.k (Y.future 0)))
local notation "e" => Y.index (Y.future 0)

def raw (hm : 1 ≤ M) :=
  (w.stage Y hm).lower (Y.remove 0) (w.stage_positive Y hm) univ

theorem raw_scale (i : I) : ((w.raw Y hm).scale i).val =
    (tile F m (if e i = Y.k then 1 else 0)).val := by
  change (Layout.size _ _ univ i).val = _
  rw [Layout.size,ite_eq_left (mem_univ _),spacing_mul,w.stage_scale,
    Slot.scale_val,Fan.level,Fan.remove]
  split
  · rw [pow_zero,inv_one,mul_one]
  rw [Letter.Period.Magnetic.Report.tile_zero]
  generalize Y.depth _ = b
  have hb := pow_pos F.ratio.property b
  change F.ratio.val^b / _ * _ = _
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hb.ne',one_mul]

local notation "E" => Mass F u

theorem release (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : Narrow Y) (hI : Interior Y) (V W : Fin n → E)
    (hz : ∀ i, Y.depth i = 0 → V i = W i)
    (hr : ∀ i, Y.depth i ≠ 0 → Release.Same h o (Y.depth i) (V i) (W i)) (z : E) :
    w.start Y η h.fit.one hm (probe h o O) V z =
      Layout.read h o (w.raw Y hm) O (update W Y.k z ∘ e) := by
  rw [start,ContinuousLinearMap.comp_apply,w.attach_apply]
  refine Layout.release_all h o hO hi (w.stage Y hm) (Y.remove 0)
    (update V Y.k z ∘ e) _ (w.stage_positive Y hm) ?_
  intro i
  by_cases ht : e i = Y.k
  · left; simp [Fan.remove,ht]
  have he : Y.remove 0 i = Y.depth (e i) := ite_eq_right ht
  simp only [comp_apply,update_of_ne ht,he]
  by_cases hu : Y.depth (e i) = 0
  · exact Or.inl ⟨hu,hz _ hu⟩
  exact Or.inr ⟨w.opened Y hm hI hc i (he.symm ▸ hu),hr _ hu⟩

end Width
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
