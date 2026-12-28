module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Rotation

/-! At every regular point of the finite move its derivative carries
the generating vector field to the same vector field at the new point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

theorem axial (x : Point 2) (j : Fin 3) :
    specialField x j j = 2*(x j)^2 - radius x^2 := by
  simp [specialField,axis]
  ring

theorem radial (x : Point 2) (j : Fin 3) :
    x ⬝ᵥ specialField x j = x j * radius x^2 := by
  rw [specialField,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,evaluate,← radius_sq]
  ring

theorem transport (h : 0 < Chart.den j s x) :
    (Chart.den j s x)⁻¹ • ((Chart.rotor j s x) *ᵥ specialField x j) =
      specialField (Chart.move j s x) j := by
  rw [rotate,axial,radial,specialField,specialField,radius_move h]
  simp only [Chart.move,Chart.normal]
  funext k
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
    show axis (d := 2) j j = 1 by simp [axis]]
  field_simp
  unfold Chart.den
  ring

theorem transport_velocity (h : 0 < Chart.den 2 s x) (ρ : ℝ) :
    (Chart.den 2 s x)⁻¹ • ((Chart.rotor 2 s x) *ᵥ velocity ρ x) =
      velocity ρ (Chart.move 2 s x) := by
  rw [velocity,velocity,mulVec_smul,smul_comm,transport h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
