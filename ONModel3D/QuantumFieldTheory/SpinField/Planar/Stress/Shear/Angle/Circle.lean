module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! Orthonormal coordinates for a great circle, and the Gram
invariance of its restriction to a magnetic diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- The standard basis in the Euclidean three-space of positions. -/
abbrev e (i : Fin 3) : Point 2 := axis i

def arc (x y : Point 2) (t : ℝ) : Point 2 := cos t • x + sin t • y

def speed (x y : Point 2) (t : ℝ) : Point 2 := (-sin t) • x + cos t • y

theorem arc_zero (x y : Point 2) : arc x y 0 = x := by simp [arc]
theorem speed_zero (x y : Point 2) : speed x y 0 = y := by simp [speed]
theorem arc_quarter (x y : Point 2) : arc x y (π / 2) = y := by simp [arc]

theorem arc_period (x y : Point 2) (t : ℝ) : arc x y (t + π) = -arc x y t := by
  simp [arc, add_comm]

theorem arc_add (x y : Point 2) (s t : ℝ) :
    arc x y (s + t) = arc (arc x y t) (speed x y t) s := by
  simp only [arc, speed, sin_add, cos_add]
  module

theorem arc_smooth (x y : Point 2) : ContDiff ℝ ∞ (arc x y) := by
  unfold arc
  fun_prop

theorem speed_smooth (x y : Point 2) : ContDiff ℝ ∞ (speed x y) := by
  unfold speed
  fun_prop

theorem arc_deriv (x y : Point 2) (t : ℝ) : HasDerivAt (arc x y) (speed x y t) t :=
  ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const y)

theorem speed_deriv (x y : Point 2) (t : ℝ) : HasDerivAt (speed x y) (-arc x y t) t := by
  rw [arc, neg_add, ← neg_smul, ← neg_smul]
  exact ((hasDerivAt_sin t).neg.smul_const x).add ((hasDerivAt_cos t).smul_const y)

structure Ortho (x y : Point 2) : Prop where
  left : radius x = 1
  right : radius y = 1
  perp : x ⬝ᵥ y = 0

theorem radius_e (i : Fin 3) : radius (e i) = 1 := by
  simp [e, axis, radius, Pi.single_apply]

theorem dot_e (x : Point 2) (i : Fin 3) : x ⬝ᵥ e i = x i := by simp [e, axis]

theorem e_dot (x : Point 2) (i : Fin 3) : e i ⬝ᵥ x = x i := by rw [dotProduct_comm, dot_e]

theorem pair_e {i j : Fin 3} (h : i ≠ j) : Ortho (e i) (e j) :=
  ⟨radius_e _, radius_e _, by rw [e_dot]; simp [e, axis, h]⟩

variable {x y z w : Point 2}

theorem Ortho.rotated (ho : Ortho x y) (t : ℝ) :
    Ortho (arc x y t) (speed x y t) := by
  have h1 := ho.left
  have h2 := ho.right
  have hx : x ⬝ᵥ x = 1 := by rw [← radius_sq, h1, one_pow]
  have hy : y ⬝ᵥ y = 1 := by rw [← radius_sq, h2, one_pow]
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans ho.perp
  have eq (p : Point 2) (hp : p ⬝ᵥ p = 1) : radius p = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ radius p from sqrt_nonneg _) zero_le_one).mp
    rw [radius_sq, hp, one_pow]
  refine ⟨eq _ ?_, eq _ ?_, ?_⟩ <;>
    simp only [arc, speed, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hx, hy, ho.perp, hyx] <;> linarith only [sin_sq_add_cos_sq t]

theorem Ortho.transfer (ho : Ortho x y) (ha : Ortho z w) :
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧ Q.mulVec x = z ∧ Q.mulVec y = w := by
  obtain ⟨P, hP, h₁, h₂⟩ := map_diagonals ho.left ho.right ho.perp
  obtain ⟨Q, hQ, h₃, h₄⟩ := map_diagonals ha.left ha.right ha.perp
  refine ⟨Q * P.transpose, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose,
      hQ, one_mul, mul_eq_one_comm.mp hP]
  · rw [← h₁, ← mulVec_mulVec, mulVec_mulVec (unitDiagonal true), hP, one_mulVec, h₃]
  · rw [← h₂, ← mulVec_mulVec, mulVec_mulVec (unitDiagonal false), hP, one_mulVec, h₄]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E}

/-- Simultaneous orthogonal invariance at two unit directions. -/
def Isotropic (F : Point 2 → E) : Prop :=
  ∀ (Q : Tensor), Q.transpose * Q = 1 → ∀ (x y : Point 2),
    radius x = 1 → radius y = 1 → ⟪F (Q.mulVec x), F (Q.mulVec y)⟫ = ⟪F x, F y⟫

theorem Isotropic.compare (hi : Isotropic F) (ho : Ortho x y) (ha : Ortho z w) (s t : ℝ) :
    ⟪F (arc x y s), F (arc x y t)⟫ = ⟪F (arc z w s), F (arc z w t)⟫ := by
  obtain ⟨Q, hQ, h₁, h₂⟩ := ha.transfer ho
  have he := hi Q hQ _ _ (ha.rotated s).left (ha.rotated t).left
  simpa only [arc, mulVec_add, mulVec_smul, h₁, h₂] using he

theorem Isotropic.stationary (hi : Isotropic F) (ho : Ortho x y) :
    Stationary (F ∘ arc x y) := by
  intro s t r
  rw [Function.comp_apply, Function.comp_apply, arc_add x y s r, arc_add x y t r]
  exact hi.compare (ho.rotated r) ho s t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
