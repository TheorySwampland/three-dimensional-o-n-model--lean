module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Atom

/-!
# Symmetry of the transfer in the radial pairing

Pushing either argument amounts to a reflection across the same
plane, including the scalar factors attached to both spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

namespace Plane

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

def bracket (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a b : Atom) : ℝ :=
  a.coeff * b.coeff * pairing G Δ a.magnetic b.magnetic

theorem bracket_comm (hc : G.IsConformal (fun _ => Δ)) (a b : Atom) :
    bracket G Δ a b = bracket G Δ b a := by
  rw [bracket, bracket, mul_comm a.coeff, pairing_symm hc]

theorem bracket_left (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a b : Atom) :
    bracket G Δ (a.push Δ) b = a.coeff * b.coeff *
      spin G 4 (Fin.append a.label b.label) (Fin.append (plane 2 ∘ a.point) b.point) := by
  rw [bracket, pairing, Atom.push_outer, Atom.push_coeff]
  have hp := ((a.push Δ).magnetic.scale_pos Δ).ne'
  rw [← mul_assoc, mul_right_comm a.coeff, mul_assoc (a.coeff * b.coeff), mul_inv_cancel₀ hp,
    mul_one]
  rfl

theorem bracket_right (hc : G.IsConformal (fun _ => Δ)) (a b : Atom) :
    bracket G Δ a (b.push Δ) = a.coeff * b.coeff *
      spin G 4 (Fin.append a.label b.label) (Fin.append a.point (plane 2 ∘ b.point)) := by
  rw [bracket, pairing_right hc, Atom.push_outer, Atom.push_coeff]
  have hp := ((b.push Δ).magnetic.scale_pos Δ).ne'
  rw [← mul_assoc, ← mul_assoc, mul_assoc (a.coeff * b.coeff), mul_inv_cancel₀ hp, mul_one]
  rfl

theorem mirror_spin (hc : G.IsConformal (fun _ => Δ)) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    spin G n l (plane 2 ∘ x) = spin G n l x := by
  have he := (conformal_spin hc n l x hx).1 (Matrix.diagonal ![1, 1, -1])
    ((4 : ℝ) • axis 2) 1 orthogonal one_pos
  rw [Real.one_rpow, one_mul] at he
  simpa only [Function.comp_def, as_frame, one_smul] using he

/-- The step operator is symmetric for the radial positive form. -/
theorem bracket_push (hc : G.IsConformal (fun _ => Δ)) (a b : Atom) :
    bracket G Δ (a.push Δ) b = bracket G Δ a (b.push Δ) := by
  have hi : Function.Injective
      (Fin.append (plane 2 ∘ a.point) b.point : Config 2 4) := by
    rw [← a.push_outer Δ]
    exact (a.push Δ).magnetic.joint_distinct b.magnetic
  have he : plane 2 ∘ (plane 2 ∘ a.point) = a.point :=
    funext fun _ => plane_involutive _ _
  have ht := mirror_spin hc (Fin.append a.label b.label) hi
  rw [map_append, he] at ht
  rw [bracket_left, bracket_right hc, ht]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
