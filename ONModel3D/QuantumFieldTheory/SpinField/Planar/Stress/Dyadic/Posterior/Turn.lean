module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.NormalRotation

/-! An orthogonal change of the two internal colors in every independent noise channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


variable {I : Type}
local notation "Group" => (SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
local notation "Plane" => (EuclideanSpace ℝ (I × Fin 2))

def colors (ξ : I × Fin 2 → ℝ) (i : I) : SpinSpace 2 :=
  WithLp.toLp 2 (fun j => ξ (i,j))

def changeColor (O : Group) (ξ : Plane) : Plane :=
  WithLp.toLp 2 (fun u => O (colors ξ.ofLp u.1) u.2)

theorem colors_change (O : Group) (ξ : Plane) (i : I) :
    colors (changeColor O ξ).ofLp i = O (colors ξ.ofLp i) := rfl

theorem change_inv (O : Group) (ξ : Plane) : changeColor O.symm (changeColor O ξ) = ξ := by
  ext u
  change O.symm (colors (changeColor O ξ).ofLp u.1) u.2 = ξ u
  rw [colors_change, O.symm_apply_apply]
  rfl

variable [Fintype I]

def diagonalTurn (I : Type) [Fintype I] (O : Group) :
    EuclideanSpace ℝ (I × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (I × Fin 2) where
  toFun := changeColor O
  invFun := changeColor O.symm
  left_inv := change_inv O
  right_inv := change_inv O.symm
  map_add' ξ η := by
    ext u
    change O (colors ξ.ofLp u.1 + colors η.ofLp u.1) u.2 =
      (O (colors ξ.ofLp u.1) + O (colors η.ofLp u.1)) u.2
    rw [map_add]
  map_smul' r ξ := by
    ext u
    change O (r • colors ξ.ofLp u.1) u.2 = (r • O (colors ξ.ofLp u.1)) u.2
    rw [map_smul]
  norm_map' ξ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j, ‖O (colors ξ.ofLp i) j‖^2) = ∑ j, ‖colors ξ.ofLp i j‖^2
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, O.norm_map]

/-- The same two-dimensional orthogonal map acts at every window. -/
def turn (I : Type) [Fintype I] (O : Group) :
    (I × Fin 2 → ℝ) ≃ᵐ (I × Fin 2 → ℝ) :=
  let L := PiLp.homeomorph 2 (fun _ : I × Fin 2 => ℝ)
  ((L.symm.trans (diagonalTurn I O).toHomeomorph).trans L).toMeasurableEquiv

theorem colors_turn (O : Group) (ξ : I × Fin 2 → ℝ) (i : I) :
    colors (turn I O ξ) i = O (colors ξ i) := rfl

theorem noise_turn (I : Type) [Fintype I] (O : Group) :
    MeasurePreserving (turn I O) (noise I) (noise I) :=
  StatisticalMechanics.PhaseDiagram.Quenched.measurePreserving_normalRotation (diagonalTurn I O)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
