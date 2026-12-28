module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Opening

/-! The reference box may be substantially larger than the inner
update. It fits inside the fixed private region, while the update
and all its neighbors are screened by the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry
open NonGaussian (betaChi)
open Trial.Magnetic (Tag old labels fresh localH)
open Trial.Substitute (Comparison Generated remain Screen Frame Background Setting)
open LayerBridge.Surface (InRegion)

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

theorem reference_width :
    1024 * t.outerRadius q.i ≤ t.extent q.i := by
  have hx : 0 ≤ t.height q.i + step t.J - t.σ :=
    sub_nonneg.mpr (t.layer_bound _ (t.layer_mem q.active)).1
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat,Past.height_succ t]
  exact (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one hx).2 (by norm_num : (0:ℝ) ≤ 1024)).trans
      (t.magnify (sub_add_cancel ..).le)

theorem reference_inside (hw : 1/g.width ≤ N^t.β) :
    move q.o (box (128 * t.outerRadius q.i)) ⊆ t.W g J := by
  refine Subset.trans ?_ (Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits q.ω q.b)
  intro x hx
  have ha := q.reference_width
  have hb := t.extent_limit q.active
  unfold w at hb
  exact Bridge.in_cube.mpr ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr (by omega)))

theorem neighborhood_cube (o : Site) (r : ℕ) :
    neighborhood (move o (box r)) ⊆ move o (box (r+1)) := by
  have h := (halo_boundary {o} r).trans
    (union_subset sdiff_subset (halo_mono (Subset.refl _) (Nat.le_succ r)))
  simpa only [halo,singleton_biUnion] using h

theorem reference_neighbors :
    neighborhood (move q.o (box (t.outerRadius q.i))) ⊆ q.T := by
  have ha := q.trial_short
  have hb := q.trial_long
  have hc := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t q.i)
  exact (neighborhood_cube q.o _).trans (inset_cube
    (t.covers q.active q.ω q.selected) (by omega))

theorem parent_neighbors (hw : 1/g.width ≤ N^t.β) :
    neighborhood q.T ⊆ t.W g J :=
  (inset_boundary _ _).trans (union_subset (q.inside_Z hw) (q.inside_T hw))

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
