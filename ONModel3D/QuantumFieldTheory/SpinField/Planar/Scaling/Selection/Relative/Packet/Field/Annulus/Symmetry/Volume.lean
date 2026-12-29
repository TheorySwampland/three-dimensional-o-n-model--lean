module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Word

/-! A signed coordinate permutation preserves Lebesgue
measure on every finite space of magnetic configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Recovery.Letter.Restart.Symmetry (point point_linear matrix matrix_point)
open MeasureTheory.Measure

def axisReflect (u : Axis) (i : Fin 3) : ℝ ≃ᵐ ℝ :=
  if (u⁻¹).flip i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

def rotate (u : Axis) : Point 2 ≃ᵐ Point 2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (u⁻¹).perm.symm).trans
    (MeasurableEquiv.piCongrRight (axisReflect u))

theorem rotate_apply (u : Axis) (x : Point 2) : rotate u x = point u x := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (u⁻¹).perm.symm
  funext i
  have he : E x ((u⁻¹).perm.symm ((u⁻¹).perm i)) = x ((u⁻¹).perm i) :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) _ x _
  rw [Equiv.symm_apply_apply] at he
  change axisReflect u i (E x i) = (u⁻¹).pull Neg.neg x i
  rw [he]
  unfold axisReflect Signed.pull Signed.twist
  split <;> rfl

theorem rotate_preserving (u : Axis) : MeasurePreserving (rotate u) := by
  have hm (i : Fin 3) : MeasurePreserving (axisReflect u i) := by
    unfold axisReflect
    split
    · exact Measure.measurePreserving_neg _
    exact MeasurePreserving.id _
  have he : MeasurePreserving (MeasurableEquiv.piCongrRight (axisReflect u)) :=
    volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
      (f := fun i => ⇑(axisReflect u i)) hm
  exact he.comp (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (u⁻¹).perm.symm)

def positions (u : Axis) (n : ℕ) : Config 2 n ≃ᵐ Config 2 n :=
  MeasurableEquiv.piCongrRight fun _ => rotate u

theorem positions_apply (u : Axis) {n : ℕ} (x : Config 2 n) :
    positions u n x = (matrix u).mulVec ∘ x :=
  funext fun i => (rotate_apply u (x i)).trans (matrix_point u (x i)).symm

theorem positions_preserving (u : Axis) (n : ℕ) : MeasurePreserving (positions u n) :=
  volume_preserving_pi (α' := fun _ : Fin n => Point 2) (β' := fun _ : Fin n => Point 2)
    (f := fun _ => ⇑(rotate u)) fun _ => rotate_preserving u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
