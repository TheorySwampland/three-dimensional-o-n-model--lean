module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering

/-! Identify the physical quarter turn with a signed coordinate
permutation. Its action sends weak lowerings in the rotating
plane to the next component with the orientation of J. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Real
open Recovery.Letter.Restart.Symmetry (Signed point matrix matrix_point)

def quarter (i j : Fin 3) : Axis :=
  (⟨Equiv.swap i j,fun k => decide (k = i)⟩ : Axis)⁻¹

theorem frame (h : i ≠ j) :
    matrix (quarter i j) = planeFrame i j (-(π/2)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [matrix_point,plane_mulVec]
  funext k
  change ((quarter i j)⁻¹).pull Neg.neg x k = _
  rw [quarter,inv_inv]
  by_cases hi : k = i
  · subst k
    rw [plane_left h]
    simp [Signed.pull,Signed.twist]
  by_cases hj : k = j
  · subst k
    rw [plane_right h]
    simp [Signed.pull,Signed.twist,h.symm]
  rw [plane_other hi hj]
  simp [Signed.pull,Signed.twist,Equiv.swap_apply_of_ne_of_ne hi hj,hi]

theorem frame_left (h : i ≠ j) :
    (planeFrame i j (-(π/2))).mulVec (axis i) = axis j := by
  rw [plane_mulVec]
  simp [plane,axis,h.symm]

theorem frame_right (h : i ≠ j) :
    (planeFrame i j (-(π/2))).mulVec (axis j) = -axis i := by
  rw [plane_mulVec]
  simp [plane,axis,h]

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

theorem action_quarter (h : i ≠ j) (v : space Q Δ) :
    action s ho (quarter i j,1) v =
      turn (magneticExtension (normalizedKernel Q)) Δ i j (-(π/2)) v := by
  rw [action_spatial,turn,← frame h,← matrix_cube]
  rfl

theorem quarter_fixed (h : i ≠ j) {x : space Q Δ} (hx : x ∈ fixed s ho) :
    turn (magneticExtension (normalizedKernel Q)) Δ i j (-(π/2)) x = x := by
  rw [← action_quarter s ho h]
  exact (mem_fixed s ho).mp hx _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
