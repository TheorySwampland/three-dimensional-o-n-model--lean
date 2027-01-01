module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Source

/-! A product of columns may enumerate the rotated support in any order. -/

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
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}

def siteEquiv (g : Group3) (e : X.image (site g.1) = Y) : ↥X ≃ ↥Y :=
  Equiv.ofBijective (fun i => ⟨site g.1 i.val,e ▸ mem_image_of_mem _ i.property⟩)
    ⟨fun _ _ h => Subtype.ext ((site g.1).injective (congrArg Subtype.val h)),fun j => by
      obtain ⟨i,hi,hj⟩ := mem_image.mp (show j.val ∈ X.image (site g.1) by rw [e]; exact j.property)
      exact ⟨⟨i,hi⟩,Subtype.ext hj⟩⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem product_source (S : Start.Source F u r θ V) {w : V} {g : Group3}
    (hw : ∀ i j, Paired θ g (S.column i w) (S.column j w))
    (e : X.image (site g.1) = Y) (f : Fin l ≃ ↥X) (f' : Fin l ≃ ↥Y) :
    Paired θ g (S.product f (fun _ => w)) (S.product f' (fun _ => w)) := by
  let σ := (f.trans (siteEquiv g e)).trans f'.symm
  have hh (i : Fin l) : (f' (σ i)).val = site g.1 (f i).val := by
    rw [show σ i = f'.symm (siteEquiv g e (f i)) from rfl, f'.apply_symm_apply]
    rfl
  have hm : Matches g σ (Start.layout F S.pos S.lower f) (Start.layout F S.pos S.lower f') := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change r • embed (f' (σ i)).val = point_linear g.1 (r • embed (f i).val)
    rw [hh,embed_site,map_smul,point_linear_apply]
  exact hm.product S.protect S.small (fun i => S.column (f i).val w)
    (fun j => S.column (f' j).val w) (fun i => hw _ _)

theorem place_source (S : Start.Source F u r θ V) {w : V} {g : Group3}
    (hw : ∀ i j, Paired θ g (S.column i w) (S.column j w)) (i : Site) :
    Paired θ g (S.place i w) (S.place (site g.1 i) w) :=
  ((hw i (site g.1 i)).move i).extend S.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
