module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Rotation

/-! Differentiate along an arbitrary spatial line. The time of the
special conformal motion may itself vary with position. -/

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

def ray (x w : Point 2) (u : ℝ) := x + u • w

theorem ray_zero (x w : Point 2) : ray x w 0 = x := by simp [ray]

theorem ray_derivative (x w : Point 2) : HasDerivAt (ray x w) w 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x

theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point 2 → F} (h : DifferentiableAt ℝ g x) (w : Point 2) :
    HasDerivAt (fun u => g (ray x w u)) (fderiv ℝ g x w) 0 := by
  have hd : HasFDerivAt g (fderiv ℝ g x) (ray x w 0) := by
    rw [ray_zero]
    exact h.hasFDerivAt
  exact hd.comp_hasDerivAt _ (ray_derivative x w)

theorem square (x w : Point 2) :
    HasDerivAt (fun u => radius (ray x w u) ^ 2) (2 * (x ⬝ᵥ w)) 0 := by
  have he : (fun u => radius (ray x w u)^2) =
      fun u : ℝ => radius x^2 + u*(2*(x ⬝ᵥ w)) + u^2*radius w^2 := by
    funext u
    simp only [ray,radius_sq,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm w x]
    ring
  rw [he]
  have h := hasDerivAt_id' (0:ℝ)
  exact (((h.mul_const (2*(x ⬝ᵥ w))).const_add _).add
    ((h.pow 2).mul_const (radius w^2))).congr_deriv (by norm_num)

theorem denominator (hf : DifferentiableAt ℝ f x) (j : Fin 3) (w : Point 2) :
    HasDerivAt (fun u => Chart.den j (f (ray x w u)) (ray x w u))
      (2 * ((f x)^2*(x ⬝ᵥ w) - f x*w j + (f x*radius x^2 - x j)*fderiv ℝ f x w)) 0 := by
  have ht := along hf w
  have hv := hasDerivAt_pi.mp (ray_derivative x w) j
  refine ((((ht.const_mul 2).mul hv).const_sub 1).add
    ((ht.pow 2).mul (square x w))).congr_deriv ?_
  simp only [Pi.pow_apply,ray_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
