module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Ray

/-! The derivative of a spatially timed special conformal move
splits into the orthogonal similarity at fixed time and the physical
velocity times the differential of the clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {f : Point 2 → ℝ}

def change (j : Fin 3) (f : Point 2 → ℝ) (x : Point 2) := Chart.move j (f x) x

theorem displacement (hf : DifferentiableAt ℝ f x) (hd : 0 < Chart.den j (f x) x)
    (w : Point 2) :
    HasDerivAt (fun u => change j f (ray x w u))
      ((Chart.den j (f x) x)⁻¹ • ((Chart.rotor j (f x) x) *ᵥ w) +
        (fderiv ℝ f x w) • specialField (change j f x) j) 0 := by
  have hn := (ray_derivative x w).sub (((along hf w).mul (square x w)).smul_const
    (axis (d := 2) j))
  have hd' := (denominator hf j w).inv (by simpa only [ray_zero] using hd.ne')
  refine (hd'.smul hn).congr_deriv ?_
  rw [rotate,specialField,change,radius_move hd]
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,ray_zero,Chart.move,Chart.normal]
  funext k
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show axis (d := 2) j j = 1 by simp [axis]]
  field_simp
  unfold Chart.den
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
