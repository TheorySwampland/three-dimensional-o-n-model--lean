module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Socket

/-! An old item can be separated by the original cube or by the
ambient Euclidean ball. The two conditions may occur together in
one exterior family, for instance after inserting a neighbouring
child into the exterior of a marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (Outside)
open Initial.Place (Valid act Clear)
open Mark (undo)
open Recovery.Letter.Restart.Symmetry (Group3)

variable {κ : Type} {F : Frame κ} {u v : ℝ} {x : Item} {q : Sphere}

def Away (F : Frame κ) (u : ℝ) (x : Item) :=
  Outside F u x ∨ 2*u + F.protect * x.last F.ratio.val ≤ QFTInfra.Foundation.radius x.center

theorem Away.free (h : Away F u x) (hA : 1 ≤ F.protect) {y : Item}
    (hy : ‖y.center‖ + F.protect * y.last F.ratio.val < u) :
    Free F.protect F.ratio.val x y := by
  rcases h with h|h
  · exact h.free hA hy
  left
  have ht := Current.Multiple.radius_triangle (x.center - y.center) y.center
  rw [sub_add_cancel] at ht
  have hp := mul_pos (zero_lt_one.trans_le hA) (Item.last_pos F.ratio_ge y)
  unfold Apart
  linarith only [h,hy,ht,hp,Current.Multiple.radius_le_norm y.center]

theorem Away.move (h : Away F v x) (hs : ‖q.1‖ + q.2.val*u ≤ v) :
    Away F u (act (undo q) x) := by
  rcases h with h|h
  · exact Or.inl (h.move hs)
  right
  rw [Letter.Period.Magnetic.Recovery.moved_center,
    Stress.Geometry.radius_smul (inv_pos.mpr q.2.property).le,Initial.Place.last]
  change 2*u + F.protect * (q.2.val⁻¹ * x.last _) ≤ _
  rw [mul_left_comm F.protect,le_inv_mul_iff₀ q.2.property,mul_add,mul_inv_cancel_left₀ q.2.property.ne']
  have ht := Current.Multiple.radius_triangle (x.center - q.1) q.1
  rw [sub_add_cancel] at ht
  linarith only [h,hs,ht,Current.Multiple.radius_le_norm q.1]

theorem Away.clear (h : Away F v x) (hs : ‖q.1‖ + q.2.val < v) : Clear F q x := by
  rcases h with h|h
  · exact h.clear hs
  left
  have ht := Current.Multiple.radius_triangle (x.center - q.1) q.1
  rw [sub_add_cancel] at ht
  have hp : 0 < q.2.val := q.2.property
  linarith only [h,hs,ht,hp,Current.Multiple.radius_le_norm q.1]

structure Cover (F : Frame κ) (u : ℝ) (O : Family) : Prop where
  valid : Valid F O
  away : ∀ i, Away F u (O.2 i)

namespace Cover

variable {O : Family}

theorem of_remote (ho : Mark.Book.Remote F O) (hu : u < 1/2) : Cover F u O := by
  refine ⟨⟨ho.legal,ho.tuned⟩,fun i => ?_⟩
  rcases ho.clear i with h|h
  · right
    linarith only [hu,h]
  left; right
  unfold Mark.Tree.Surround at h
  linarith only [hu,h]

theorem join (h : Cover F u O) (hA : 1 ≤ F.protect) (w : Slot.Local F u) :
    Valid F (Flow.join O w.val) :=
  ⟨Legal.join h.valid.1 w.property.1 fun i j => (h.away i).free hA (w.property.2.2 j),
    Slot.tuned_join F h.valid.2 w.property.2.1⟩

theorem turn (h : Cover F u O) (g : Group3) : Cover F u (family g O) := by
  refine ⟨⟨legal g h.valid.1,tuned g h.valid.2⟩,fun i => ?_⟩
  change Away F u (item g (O.2 i))
  rw [Away,Outside,last,hole,center_item,radius_spin,LinearIsometryEquiv.norm_map]
  exact h.away i

end Cover
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
