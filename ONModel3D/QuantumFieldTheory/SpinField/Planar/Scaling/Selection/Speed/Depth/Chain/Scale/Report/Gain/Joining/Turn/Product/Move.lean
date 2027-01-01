module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend

/-! Moving a singleton and extending its collar preserve the signed observation identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}

theorem Paired.includeCell {x : Space F u r X} {y : Space F u r Y}
    (h : Paired η g x y) (hv : u ≤ v) (hx : X ⊆ X') (hy : Y ⊆ Y') :
    Paired η g (Start.includeCell F r hv hx x) (Start.includeCell F r hv hy y) := by
  intro T U ht hu hp
  refine h (T.comp (Start.includeCell F r hv hx)) (U.comp (Start.includeCell F r hv hy))
    (tested_reindex _ _ ht) (tested_reindex _ _ hu) ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Start.includeCell_point,Start.includeCell_point]
  exact hp _ _ he

theorem Paired.extend {x : Space F u r X} {y : Space F u r Y}
    (h : Paired η g x y) (hv : u ≤ v) :
    Paired η g (Bundle.extend F r hv X x) (Bundle.extend F r hv Y y) :=
  h.includeCell hv (Finset.Subset.refl X) (Finset.Subset.refl Y)

open Letter.Period.Magnetic.Placement (translate)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)

theorem translated (i : Site) (w : Family) (r : ℝ) :
    nodes (translate (r • embed i) w) =
      (nodes w).image (Letter.Period.Magnetic.Placement.shift (r • embed i)) := by
  rw [nodes,nodes,Finset.image_image]
  rfl

theorem polarity_translate (g : Group3) (i : Site) (w : Family) (r : ℝ) :
    polarity g.2 (translate (r • embed i) w) = polarity g.2 w := by
  refine Finset.prod_congr rfl fun j _ => ?_
  let b (a : Item) := if a.marks = 0 then g.2.sign a.pin.2.2 else 1
  change b (Letter.Period.Magnetic.Placement.shift (r • embed i) (w.2 j)) = b (w.2 j)
  cases w.2 j <;> rfl


theorem Paired.move {x y : Space F u r {0}} (h : Paired η g x y) (i : Site) :
    Paired η g (Start.move F u r i x) (Start.move F u r (site g.1 i) y) := by
  intro T U ht hu hp
  refine h (T.comp (Start.move F u r i)) (U.comp (Start.move F u r (site g.1 i)))
    (tested_reindex _ _ ht) (tested_reindex _ _ hu) ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Start.move_point,Start.move_point,← polarity_translate g i a.val r]
  refine hp _ _ ?_
  change (nodes (translate (r • embed i) a.val)).image _ =
    nodes (translate (r • embed (site g.1 i)) b.val)
  rw [translated,translated,← he,Finset.image_image,Finset.image_image]
  refine congrArg (fun f => (nodes a.val).image f) (funext fun z => ?_)
  have hi (y : QFTInfra.Foundation.Point 2) :
      point_linear g.1 (y + r • embed i) = point_linear g.1 y + r • embed (site g.1 i) := by
    rw [map_add,map_smul,embed_site,point_linear_apply g.1 (embed i)]
  rcases z with ⟨y,d,j⟩|⟨y,d,j⟩
  · exact congrArg Sum.inl (Prod.ext (hi y) rfl)
  exact congrArg Sum.inr (Prod.ext (hi y) rfl)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
