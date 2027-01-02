module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale

/-! Period dilations of the complete finite input preserve legality, lattice radii and the observed value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

def ball (a : Spacing) (s : Flow.Sphere) : Flow.Sphere := (a.val • s.1,a*s.2)

theorem center (a : Spacing) (s : Flow.Sphere) : (ball a s).1 = a.val • s.1 := rfl

theorem length (a : Spacing) (s : Flow.Sphere) : (ball a s).2.val = a.val*s.2.val := rfl

theorem proper {k : ℤ} (ha : a.val = F.period^k) (hw : Proper F w) :
    Proper F (shrinkBy a w) :=
  ⟨(legal_scale a w.2).mpr hw.legal,Slot.tuned_shrink F ha hw.tuned⟩

theorem observed {W : Flow.Family → ℝ} (hi : Place.Invariant F W)
    {k : ℤ} (ha : a.val = F.period^k) (hw : Proper F w) : W w = W (shrinkBy a w) := by
  have hv := proper ha hw
  apply hi (0,a) w _ ⟨hw.legal,hw.tuned⟩ ⟨hv.legal,hv.tuned⟩
  have he : Place.act (0,a) = Item.scale a := by
    funext i
    rw [Place.act]
    generalize Item.scale a i = j
    cases j <;> simp [Letter.Period.Magnetic.Placement.shift]
  rw [he,Mark.Tree.nodes_scale]

theorem entry (a : Spacing) (he : Room.Entry A B q b w) :
    Room.Entry A B (ball a q) b (shrinkBy a w) := by
  refine ⟨(legal_scale a w.2).mpr he.legal,fun i => ?_,he.small,fun i hi => ?_⟩
  · change 16*A*(ball a q).2.val ≤
      max (radius ((ball a q).1-((w.2 i).scale a).center)) ((w.2 i).scale a).first
    rw [center,length,Item.center_scale,← smul_sub,Stress.Geometry.radius_smul a.property.le,
      Item.first_scale,mul_left_comm (16*A)]
    exact le_max_iff.mpr ((le_max_iff.mp (he.thick i)).imp
      (fun h => mul_le_mul_of_nonneg_left h a.property.le)
      (fun h => mul_le_mul_of_nonneg_left h a.property.le))
  change (ball a q).2.val + A*(b.val*((w.2 i).scale a).first) <
    radius (((w.2 i).scale a).center-(ball a q).1)
  rw [center,length,Item.center_scale,← smul_sub,Stress.Geometry.radius_smul a.property.le,
    Item.first_scale,mul_left_comm b.val,mul_left_comm A,← mul_add]
  exact mul_lt_mul_of_pos_left (he.avoid i ((Item.marks_scale a (w.2 i)).symm.trans hi)) a.property

theorem sift (a : Spacing) (S : Set (Flow.Sphere × Item)) (q : Flow.Sphere) (w : Flow.Family)
    (hc : ∀ i : Item, (ball a q,i.scale a) ∈ S ↔ (q,i) ∈ S) :
    Flow.sift S (ball a q) (shrinkBy a w) = shrinkBy a (Flow.sift S q w) := by
  have he : (univ.filter fun i => (ball a q,(w.2 i).scale a) ∈ S) =
      univ.filter fun i => (q,w.2 i) ∈ S := by
    exact filter_congr fun i _ => hc (w.2 i)
  let selected (s : Finset (Fin w.1)) : Flow.Family :=
    ⟨s.card,fun i => (w.2 (s.orderEmbOfFin rfl i)).scale a⟩
  exact congrArg selected he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
