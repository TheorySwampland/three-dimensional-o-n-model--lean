module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Layout

/-! Normal comparisons allow a different translation before and after a coarse step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine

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
open Turn (polarity_assemble tested_slot assembled)
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

open QFTInfra.Foundation (Point)
variable {a b : Point 2}
variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}


def image (g : Group3) (b : Point 2) (x : Item) :=
  Letter.Period.Magnetic.Placement.shift b (Cube.item g x)

def Twin (η : Wide) (g : Group3) (b : Point 2) (x : Space F u r X) (y : Space F u r Y) :=
  ∀ (L : Space F u r X →L[ℝ] ℝ) (R : Space F u r Y →L[ℝ] ℝ),
    Tested L → Tested R →
    (∀ (i : Fiber F u r X) (j : Fiber F u r Y),
      (nodes i.val).image (image g b) = nodes j.val →
        L (Support.point η i) = polarity g.2 i.val * R (Support.point η j)) →
      L x = R y

variable {x z : Space F u r X} {y w : Space F u r Y}

theorem Twin.smul (h : Twin η g b x y) (c : ℝ) : Twin η g b (c • x) (c • y) := by
  intro L R hl hr hp
  rw [map_smul,map_smul,h L R hl hr hp]

theorem Twin.add (h : Twin η g b x y) (h' : Twin η g b z w) : Twin η g b (x+z) (y+w) := by
  intro L R hl hr hp
  rw [map_add,map_add,h L R hl hr hp,h' L R hl hr hp]

theorem Twin.sub (h : Twin η g b x y) (h' : Twin η g b z w) : Twin η g b (x-z) (y-w) := by
  intro L R hl hr hp
  rw [map_sub,map_sub,h L R hl hr hp,h' L R hl hr hp]

theorem zero : Twin η g b (0 : Space F u r X) (0 : Space F u r Y) := by
  intro L R _ _ _
  rw [map_zero,map_zero]

theorem total {I J : Type*} [Fintype I] [Fintype J] (p : I ≃ J)
    {x : I → Space F u r X} {y : J → Space F u r Y}
    (h : ∀ i, Twin η g b (x i) (y (p i))) :
    Twin η g b (∑ i, x i) (∑ j, y j) := by
  intro L R hl hr hp
  rw [map_sum,map_sum]
  exact Fintype.sum_equiv p _ _ fun i => h i L R hl hr hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
