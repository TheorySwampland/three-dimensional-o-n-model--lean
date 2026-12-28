module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane

/-! Summing the three plane accelerations implements the spherical
Laplacian on a function of the dot product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar

open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry Stress.Insertion.Radial
open Matrix Polynomial Real
open scoped InnerProductSpace Topology ContDiff

variable {i j : Fin 3} {x y : Point 2}

theorem plane_unit (h : i ≠ j) (t : ℝ) (hx : radius x = 1) : radius (plane i j t x) = 1 := by
  rw [← plane_mulVec,radius_mulVec (plane_orthogonal h t),hx]

def chord (x y : Point 2) (i j : Fin 3) : ℝ := x i*y i + x j*y j

def area (x y : Point 2) (i j : Fin 3) : ℝ := x j*y i - x i*y j

theorem plane_dot (x y : Point 2) (i j : Fin 3) (t : ℝ) :
    plane i j t x ⬝ᵥ y = x ⬝ᵥ y + (cos t - 1) * chord x y i j + sin t * area x y i j := by
  simp only [plane,add_dotProduct,smul_dotProduct,smul_eq_mul,axis,single_dotProduct,one_mul,
    area,chord]
  ring

theorem area_sum (hx : radius x = 1) (hy : radius y = 1) :
    area x y 0 1 ^ 2 + area x y 0 2 ^ 2 + area x y 1 2 ^ 2 = 1 - (x ⬝ᵥ y)^2 := by
  have h : (x ⬝ᵥ x) * (y ⬝ᵥ y) = 1 := by rw [← radius_sq,← radius_sq,hx,hy]; norm_num
  rw [← h]
  change Fin 3 → ℝ at x y
  have he (v w : Point 2) : v ⬝ᵥ w = v 0*w 0 + v 1*w 1 + v 2*w 2 :=
    Fin.sum_univ_three (fun i => v i * w i)
  simp only [area,he]
  ring

theorem chord_sum (x y : Point 2) :
    chord x y 0 1 + chord x y 0 2 + chord x y 1 2 = 2 * (x ⬝ᵥ y) := by
  have he (v w : Point 2) : v ⬝ᵥ w = v 0*w 0 + v 1*w 1 + v 2*w 2 :=
    Fin.sum_univ_three (fun i => v i * w i)
  simp only [chord,he]
  ring

def argument (x y : Point 2) (i j : Fin 3) (s : ℝ) := (1 - plane i j s x ⬝ᵥ y)/2

def velocity (x y : Point 2) (i j : Fin 3) (s : ℝ) :=
  (sin s * chord x y i j - cos s * area x y i j)/2

theorem argument_deriv (x y : Point 2) (i j : Fin 3) (s : ℝ) :
    HasDerivAt (argument x y i j) (velocity x y i j s) s := by
  unfold argument
  simp only [plane_dot]
  have hd := (((Real.hasDerivAt_cos s).sub_const 1).mul_const (chord x y i j)).const_add
    (x ⬝ᵥ y)
  have hh := ((hd.add ((Real.hasDerivAt_sin s).mul_const (area x y i j))).const_sub 1).div_const 2
  convert hh using 1
  unfold velocity
  ring

theorem velocity_deriv (x y : Point 2) (i j : Fin 3) :
    HasDerivAt (velocity x y i j) (chord x y i j/2) 0 := by
  simpa only [cos_zero,sin_zero,neg_zero,zero_mul,one_mul,sub_zero] using!
    ((((Real.hasDerivAt_sin 0).mul_const (chord x y i j)).sub
      ((Real.hasDerivAt_cos 0).mul_const (area x y i j))).div_const 2)

def curvature (l : ℕ) (x y : Point 2) (i j : Fin 3) :=
  let a := (1 - x ⬝ᵥ y)/2
  aeval a (derivative (derivative (shiftedLegendre l))) * (area x y i j)^2 / 4 +
    aeval a (derivative (shiftedLegendre l)) * chord x y i j / 2

theorem leg_deriv (l : ℕ) (x y : Point 2) (i j : Fin 3) :
    deriv (fun s => leg l (plane i j s x ⬝ᵥ y)) =
      fun s => aeval (argument x y i j s) (derivative (shiftedLegendre l)) *
        velocity x y i j s := by
  funext s
  exact (((shiftedLegendre l).hasDerivAt_aeval _).comp_of_eq s (argument_deriv x y i j s) rfl).deriv

theorem leg_twice (l : ℕ) (x y : Point 2) (i j : Fin 3) :
    deriv (deriv (fun s => leg l (plane i j s x ⬝ᵥ y))) 0 = curvature l x y i j := by
  rw [leg_deriv]
  have hh := ((derivative (shiftedLegendre l)).hasDerivAt_aeval _).comp_of_eq 0
    (argument_deriv x y i j 0) rfl
  refine (hh.mul (velocity_deriv x y i j)).deriv.trans ?_
  simp only [Function.comp_apply,argument,plane_zero,velocity,sin_zero,cos_zero,curvature]
  ring

theorem leg_sum (l : ℕ) (hx : radius x = 1) (hy : radius y = 1) :
    curvature l x y 0 1 + curvature l x y 0 2 + curvature l x y 1 2 =
      -energy l * leg l (x ⬝ᵥ y) := by
  unfold curvature leg
  rw [← value]
  let a := (1-x ⬝ᵥ y)/2
  linear_combination
    (aeval a (derivative (derivative (shiftedLegendre l))) / 4) * area_sum hx hy +
    (aeval a (derivative (shiftedLegendre l)) / 2) * chord_sum x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar
end
