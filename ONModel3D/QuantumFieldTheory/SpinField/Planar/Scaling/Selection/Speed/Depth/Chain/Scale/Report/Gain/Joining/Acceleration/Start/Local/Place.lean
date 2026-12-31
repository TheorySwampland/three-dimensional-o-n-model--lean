module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame

/-! A cleared sphere is sufficient for placing any member of the packet, including in the hole of an existing concentric chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}


open Letter.Period.Magnetic.Initial.Place (Clear)
open Stress.Fixed.Construction.Mesh.Root (embed)

theorem clear_free {x : Item} (q : Sphere) (hc : Clear F q x)
    {j : Item} (hj : radius (j.center - q.1) + F.protect * j.last F.ratio.val < q.2.val) :
    Free F.protect F.ratio.val x j := by
  rcases hc with hc | hc
  · left
    have ht := dist_triangle (center x.center) (center j.center) (center q.1)
    simp only [dist_center] at ht
    unfold Apart
    linarith only [hc,hj,ht]
  · right; right
    have ht := dist_triangle (center j.center) (center q.1) (center x.center)
    simp only [dist_center,radius_flip q.1 x.center] at ht
    unfold Within
    linarith only [hc,hj,ht]

theorem clear_branch {u : ℝ} (h : Fit F) (p : Slot.Placement F u)
    (hu : u < 1/2) (hl : 1/3 ≤ u) (hc : ∀ j, Clear F (y,a) (w.2 j))
    (i : Fin F.ends.count) (n : ℕ) :
    FreePair F.protect F.ratio.val w (branch F i y a n) := by
  intro j t
  refine clear_free (y,a) (hc j) ?_
  let x := Slot.arm F n (F.lowWord i)
  have hh := (Slot.valid_arm h hu (p.localWord i) hl n).unit h.one hu t
  change radius ((Letter.Period.Magnetic.Placement.shift y ((x.2 t).scale a)).center - y) +
    F.protect * (Letter.Period.Magnetic.Placement.shift y ((x.2 t).scale a)).last _ < a.val
  rw [center_shift,add_sub_cancel_right,Letter.Period.Magnetic.Placement.last_shift,
    Item.last_scale,Item.center_scale,radius_smul a.property.le,mul_left_comm F.protect,← mul_add]
  exact mul_lt_of_lt_one_right a.property hh

theorem supported {u v r : ℝ} (h : Fit F) (p : Slot.Placement F u)
    (hu : u < 1/2) (hl : 1/3 ≤ u) {X : Finset Site}
    (hw : Support.Carrier F v r X w) (hc : ∀ j, Clear F (y,a) (w.2 j))
    {z : ℤ} (ha : a.val = F.period^z) (t : Site) (ht : ‖y - r • embed t‖ + a.val*u ≤ v)
    (i : Fin F.ends.count) (n : ℕ) :
    Support.Carrier F v r (insert t X) (Flow.join w (branch F i y a n)) := by
  obtain ⟨h₁,h₂,h₃⟩ := branch_valid h p hu hl ha i y n
  refine Support.joined (hw.enlarge le_rfl (Finset.subset_insert _ _))
    ⟨h₁,h₂,fun j => ⟨t,Finset.mem_insert_self _ _,?_⟩⟩ (clear_branch h p hu hl hc i n)
  have hd := dist_triangle ((branch F i y a n).2 j).center y (r • embed t)
  simp only [dist_eq_norm] at hd
  linarith only [ht,h₃ j,hd]

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
