module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Arm

/-! The common pointwise cap on the interface of both endpoints.
The contracted block can be pinned along with the actual field because
the whole block lies outside the quarter-scale neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge
open Ring.Patch (fixed oneRoot)

theorem arms (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ β, ∀ hb : β ∈ Set.Ioc 0 betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ N : ℕ, Arm (freeGraph hb.1.le (box N)) (offset s N) (right s N) β H s ∧
        Arm (mergedGraph hb.1.le s N) (mergedPos s N) ((left s N).image some) β H s := by
  obtain ⟨H,hH,h⟩ := remote_of_boundedTwist ht
  refine ⟨H,hH,fun β hb s hs N => ⟨?_,?_⟩⟩
  · intro y hy _
    refine h β hb s hs N y _ fun i hi => ?_
    have hi' := mem_box_norm.mp (mem_right.mp hi)
    have hu := norm_le_norm_sub_add (y.val - Wire.center s) (i.val - Wire.center s)
    rw [sub_sub_sub_cancel_right,norm_sub_rev y.val i.val] at hu
    unfold offset at hy
    linarith only [hy,hi',hu]
  · intro y hy hy'
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    cases y with
    | none =>
      change ‖Wire.center s‖ ≤ _ at hy'
      rw [center_norm] at hy'
      linarith only [hs',hy']
    | some y =>
      change 5*(s:ℝ) ≤ 4*‖y.val‖ at hy
      change ‖y.val‖ ≤ 3*(s:ℝ) at hy'
      have hgy : y.val ∈ box (10*s) := by
        rw [mem_box_norm]
        push_cast
        linarith only [hs',hy']
      have he : oneRoot (right s N) y = some y := by
        rw [← right_eq]
        exact right_some hs hgy
      have hm := fixed_merged (freeGraph hb.1.le (box N)) (right s N) (left s N) y
      rw [he,← right_eq] at hm
      refine hm.trans (h β hb s hs N y _ fun i hi => ?_)
      rcases Finset.mem_union.mp hi with hi|hi
      · have hd := norm_le_norm_sub_add y.val i.val
        rw [norm_sub_rev] at hd
        linarith only [hd,hy,mem_box_norm.mp (mem_left.mp hi)]
      · have hc := norm_le_norm_sub_add (Wire.center s) i.val
        rw [center_norm,norm_sub_rev] at hc
        linarith only [hc,hs',hy',mem_box_norm.mp (mem_right.mp hi),
          norm_le_norm_sub_add i.val y.val]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
