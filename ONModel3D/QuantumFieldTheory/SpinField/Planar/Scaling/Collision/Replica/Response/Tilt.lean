module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth

/-! First-order comparison of angular integrals under a signed vertical
field and its absolute value, as in `xy-cft/endpoint/finite.md`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Tilt (angle_eq reading_positive reading_signed compare_exp)

variable {I E : Type} [Fintype I] [Fintype E]

theorem angle_compare (g : Graph I E) {w : I → ℝ} {K ε : ℝ} {P : Test I}
    (hw : 0 ≤ w) (he : |ε| ≤ 1) (hP : Smooth P) (hp : Pays g w P K)
    (v : I → ℝ) (p : XY.Charge I) (L : List I) :
    0 ≤ angle g v p L (fun u y => K + ε * probe w u y) + angle g |v| p L P := by
  have hQ : Smooth (fun u y => K + ε * probe w u y) :=
    (Smooth.const K).add ((Smooth.probe w).const_mul ε)
  rw [angle_eq g p L v _ hQ,angle_eq g p L |v| P hP]
  simp only [Pi.abs_apply,abs_abs,← mul_add]
  refine mul_nonneg (Real.exp_pos _).le (compare_exp _ _ ?_ v)
  intro X Y
  rw [reading_signed,reading_positive]
  exact mixed g hw he hP hp p (L ++ X) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
