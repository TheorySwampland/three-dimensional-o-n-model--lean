module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Motion

/-! Extend the true reader by the unmodified observed values on unused words. Scaling the printed labels and pulling back the unused values are exact inverse operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Reconcile.Dynamic (physical)

def undo (a : Spacing) : Spacing := ⟨a.val⁻¹,inv_pos.mpr a.property⟩

theorem undo_leg (a : Spacing) (q : Leg) : resizeLeg (undo a) (resizeLeg a q) = q := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change a.val⁻¹ • a.val • q.1 = _
    rw [smul_smul,inv_mul_cancel₀ a.property.ne',one_smul]
  change a.val⁻¹*(a.val*q.2.1.val) = _
  rw [← mul_assoc,inv_mul_cancel₀ a.property.ne',one_mul]

def complete (L : Space Direction →ₗ[Direction] Direction) (O : Multiset Leg → Prop)
    (P : ℕ) (a : Spacing) (f : Multiset Leg → Direction) :
    Space Direction →ₗ[Direction] Direction :=
  Cut.Free.functional fun w => if Mixed O P w then L (w.map (token Direction)).prod
    else f (w.map (resizeLeg (undo a)))

theorem complete_word (L : Space Direction →ₗ[Direction] Direction) (O : Multiset Leg → Prop)
    (P : ℕ) (a : Spacing) (f : Multiset Leg → Direction) (w : Multiset Leg) :
    complete L O P a f (w.map (token Direction)).prod =
      if Mixed O P w then L (w.map (token Direction)).prod else f (w.map (resizeLeg (undo a))) := by
  have h := Cut.Free.functional_product (fun u : Multiset Leg =>
    if Mixed O P u then L (u.map (token Direction)).prod else f (u.map (resizeLeg (undo a)))) id w
  rw [Multiset.map_id] at h
  exact h

theorem agrees (L : Space Direction →ₗ[Direction] Direction) (O : Multiset Leg → Prop)
    (P : ℕ) (a : Spacing) (f : Multiset Leg → Direction) : Agrees L (complete L O P a f) O P := by
  intro w hw u hu
  rw [complete_word,ite_eq_left (show Mixed O P (w+u) from ⟨w,u,hw,hu,rfl⟩)]

theorem rescale (L : Space Direction →ₗ[Direction] Direction)
    (a : Spacing) (b : Book κ) (t : F.Tone) (u : Words t) :
    physical b (scaled L a) t u =
      L (((u.map (resizeLeg a ∘ lettersAt b t)).map (token Direction)).prod) := by
  rw [physical,scaled_apply,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  refine congrArg L (congrArg Multiset.prod (Multiset.map_congr rfl fun q _ => ?_))
  exact move_token _ _ _

theorem completed (L : Space Direction →ₗ[Direction] Direction) (O : Multiset Leg → Prop)
    (P : ℕ) (a : Spacing) (f : Multiset Leg → Direction) (b : Book κ) (t : F.Tone) (u : Words t) :
    physical b (scaled (complete L O P a f) a) t u =
      if Mixed O P (u.map (resizeLeg a ∘ lettersAt b t)) then physical b (scaled L a) t u
      else f (u.map (lettersAt b t)) := by
  rw [rescale,rescale,complete_word]
  split
  · rfl
  rw [Multiset.map_map]
  exact congrArg f (Multiset.map_congr rfl fun q _ => undo_leg a _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
