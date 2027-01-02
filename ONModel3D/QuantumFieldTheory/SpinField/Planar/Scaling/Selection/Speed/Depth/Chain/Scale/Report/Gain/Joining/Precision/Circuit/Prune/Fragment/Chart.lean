module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fragment.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
import Mathlib.Tactic.Ring

/-! Undo a physical sphere without changing the number of marks. The gap cutoff changes by exactly the radius of the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment

open Critical Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch first last center size)
open Diagram.Forest (children subtree)
open Spherical.Mixed
open Spherical.Mixed.Interior (domain)
open scoped Classical

variable {κ : Type} {s : Shape} {F : Frame κ} {x : Diagram.Data s}
    {i : Chain s} {j : Branch s} {n : ℕ}

open Letter.Period.Magnetic.Placement (place shift center_shift last_shift first_shift marks_shift)
open Mark (undo)

variable {w : Family} {p : Point 2} {a : Spacing} {B D L : ℝ}

def chart (p : Point 2) (a : Spacing) (w : Family) :=
  place (undo (p,a)).1 (undo (p,a)).2 w

theorem chart_item (p : Point 2) (a : Spacing) (w : Family) (k : Fin w.1) :
    (chart p a w).2 k = Letter.Period.Magnetic.Placement.shift (undo (p,a)).1 ((w.2 k).scale (undo (p,a)).2) := rfl

theorem chart_size (p : Point 2) (a : Spacing) (w : Family) : (chart p a w).1 = w.1 := rfl

theorem chart_count (p : Point 2) (a : Spacing) (w : Family) :
    Flow.count (chart p a w).2 = Flow.count w.2 := by
  change (∑ k : Fin w.1, ((chart p a w).2 k).marks) = ∑ k, (w.2 k).marks
  refine sum_congr rfl fun k _ => ?_
  rw [chart_item,marks_shift,Item.marks_scale]

theorem chart_radius (p : Point 2) (a : Spacing) (w : Family) (k : Fin w.1) (B D : ℝ) :
    radius (((chart p a w).2 k).center) + D*((chart p a w).2 k).last B =
      a.val⁻¹ * (radius ((w.2 k).center - p) + D*(w.2 k).last B) := by
  rw [chart_item,center_shift,last_shift,Item.center_scale,Item.last_scale]
  change radius (a.val⁻¹ • (w.2 k).center + -(a.val⁻¹ • p)) +
    D*(a.val⁻¹*(w.2 k).last B) = _
  rw [← sub_eq_add_neg,← smul_sub,Stress.Geometry.radius_smul (inv_pos.mpr a.property).le]
  ring

theorem chart_gap (p : Point 2) (a : Spacing) (w : Family) :
    Flow.gaps (chart p a w).2 2 = Flow.gaps w.2 (2*a.val) := by
  let z := fun i => (w.2 i).center
  let s := fun i => (w.2 i).first
  have h := Volume.omega_scale z s (inv_pos.mpr a.property) (mul_pos zero_lt_two a.property).le
  rw [mul_left_comm,inv_mul_cancel₀ a.property.ne',mul_one] at h
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (Volume.omega_translate _ _ (undo (p,a)).1 _)
  change Volume.omega (fun i : Fin w.1 => ((chart p a w).2 i).center)
    (fun i : Fin w.1 => ((chart p a w).2 i).first) 2 = _
  simp only [chart_item,center_shift,first_shift,Item.center_scale,Item.first_scale]
  rfl

theorem chart_legal (p : Point 2) (a : Spacing) (hw : Legal D B w.2) :
    Legal D B (chart p a w).2 :=
  Letter.Period.Magnetic.Placement.legal_place _ _ hw

theorem chart_tuned (p : Point 2) (ht : F.Tuned w) {j : ℤ} (ha : a.val = F.period^j) :
    F.Tuned (chart p a w) := by
  refine Letter.Period.Magnetic.Placement.tuned_place _ _ (p := -j) ?_ ht
  exact (congrArg (·⁻¹) ha).trans (zpow_neg _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end
