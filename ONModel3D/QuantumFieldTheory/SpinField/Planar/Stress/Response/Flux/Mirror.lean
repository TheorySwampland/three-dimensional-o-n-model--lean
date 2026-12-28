module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Coefficient

/-! Central inversion of the second-order Taylor data. The quadratic
velocity is even in displacement and its angular velocity is odd. The
oriented flux is unchanged when all three vertices are inverted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


def mirror (o x : Point 2) : Point 2 := (2 : ℝ) • o - x

theorem mirror_sub (o x y : Point 2) : mirror o x - mirror o y = -(x - y) := by
  unfold mirror
  abel

theorem mirror_center (o x y : Point 2) :
    Chain.center (mirror o x) (mirror o y) = mirror o (Chain.center x y) := by
  unfold Chain.center mirror
  module

theorem mirror_centroid (o x y z : Point 2) :
    Chain.centroid (mirror o x) (mirror o y) (mirror o z) =
      mirror o (Chain.centroid x y z) := by
  unfold Chain.centroid mirror
  module

theorem point_mirror (o x y z : Point 2) (s t : ℝ) :
    point (mirror o x) (mirror o y) (mirror o z) s t = mirror o (point x y z s t) := by
  unfold point ray mirror
  module

/-- Pull back a rigid velocity by reflection of its argument only. -/
def pull (o : Point 2) : Chain.Motion →ₗ[ℝ] Chain.Motion where
  toFun X := (X.1 + ((2 : ℝ) • o) ⨯₃ X.2, -X.2)
  map_add' X Y := by
    apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' t X := by
    apply Prod.ext <;> simp [smul_add]

theorem pull_rotation (o : Point 2) (X : Chain.Motion) : (pull o X).2 = -X.2 := rfl

theorem pull_velocity (o : Point 2) (X : Chain.Motion) (x : Point 2) :
    Chain.velocity (pull o X) (mirror o x) = Chain.velocity X x := by
  change (X.1 + ((2 : ℝ) • o) ⨯₃ X.2) + mirror o x ⨯₃ (-X.2) = _
  simp only [mirror, Chain.velocity, map_sub, LinearMap.sub_apply, map_neg]
  abel

theorem pull_rigidFlux (o : Point 2) (X : Chain.Motion) (x y z : Point 2) :
    Chain.rigidFlux (pull o X) (mirror o x) (mirror o y) (mirror o z) =
      Chain.rigidFlux X x y z := by
  simp only [Chain.rigidFlux, mirror_centroid, pull_velocity, mirror_sub, map_neg,
    LinearMap.neg_apply, neg_neg]

theorem quadratic_mirror (v : Point 2 → Point 2) (o x : Point 2) :
    quadratic v o (mirror o x) = quadratic v o x := by
  rw [quadratic, quadratic, show mirror o x - o = -(x-o) by unfold mirror; module]
  simp only [map_neg, neg_apply, neg_neg]

theorem angular_neg (D : Differential) : angular (-D) = -angular D := by
  funext i
  fin_cases i <;> simp [angular] <;> ring

theorem rigid_mirror {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) (o x : Point 2) :
    rigid (quadratic v o) (mirror o x) = pull o (rigid (quadratic v o) x) := by
  have hd : fderiv ℝ (quadratic v o) (mirror o x) = -fderiv ℝ (quadratic v o) x := by
    rw [(quadratic_derivative hv o _).fderiv, (quadratic_derivative hv o _).fderiv,
      show mirror o x - o = -(x-o) by unfold mirror; module, map_neg]
  apply Prod.ext
  · simp only [rigid, jet, hd, angular_neg, quadratic_mirror]
    change _ = quadratic v o x - x ⨯₃ angular (fderiv ℝ (quadratic v o) x) +
      ((2 : ℝ) • o) ⨯₃ angular (fderiv ℝ (quadratic v o) x)
    simp only [mirror, map_sub, LinearMap.sub_apply, map_neg]
    abel
  · simp only [pull_rotation, rigid, jet, hd, angular_neg]

theorem triangle_mirror (v : Point 2 → Point 2) (o x y z : Point 2) :
    triangle (quadratic v o) (mirror o x) (mirror o y) (mirror o z) =
      triangle (quadratic v o) x y z := by
  simp only [triangle, point_mirror, quadratic_mirror, mirror_sub, map_neg,
    LinearMap.neg_apply, neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
