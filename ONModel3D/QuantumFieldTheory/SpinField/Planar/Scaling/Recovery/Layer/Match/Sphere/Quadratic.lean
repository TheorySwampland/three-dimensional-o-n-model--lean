module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Product
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bilinear identities for arbitrary readouts with finite second
moment. The scalar discriminant argument is shared between the
ordinary and the reflected form. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open MeasureTheory Critical
variable {μ : FieldLaw 2} {X Y Z : Row}

theorem square.join (hx : X.square μ) (hy : Y.square μ) (a b : ℝ) :
    (X.join Y a b).square μ := by
  have hh := ((Integrable.const_mul hx (2*a^2)).add (Integrable.const_mul hy (2*b^2)))
  refine hh.mono' (((X.join Y a b).continuous_apply.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  change ‖(a*X.apply ω+b*Y.apply ω)^2‖ ≤ 2*a^2 * X.apply ω ^ 2 + 2*b^2 * Y.apply ω ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (a*X.apply ω-b*Y.apply ω)]

theorem pair_join_left (hx : X.square μ) (hy : Y.square μ) (hz : Z.square μ)
    (a b : ℝ) :
    pair μ (X.join Y a b) Z = a*pair μ X Z + b*pair μ Y Z := by
  simp only [pair,join_apply,add_mul,mul_assoc]
  rw [integral_add ((hx.product hz).const_mul a) ((hy.product hz).const_mul b),
    integral_const_mul,integral_const_mul]

theorem pair_join_right (hx : X.square μ) (hy : Y.square μ) (hz : Z.square μ)
    (a b : ℝ) :
    pair μ Z (X.join Y a b) = a*pair μ Z X + b*pair μ Z Y := by
  rw [pair_symm,pair_join_left hx hy hz,pair_symm μ X,pair_symm μ Y]

theorem quadratic {A B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t*(t*A+C)+(t*C+B)) : C^2 ≤ A*B := by
  have he : ∀ t : ℝ, 0 ≤ A*(t*t)+(2*C)*t+B := fun t => (h t).trans_eq (by ring)
  have hn := discrim_le_zero he
  rw [discrim] at hn
  linarith only [hn]

theorem pair_sq (hx : X.square μ) (hy : Y.square μ) :
    pair μ X Y ^ 2 ≤ pair μ X X * pair μ Y Y := by
  refine quadratic fun t => ?_
  have hh := pair_nonneg μ (X.join Y t 1)
  rw [pair_join_left hx hy (hx.join hy t 1),pair_join_right hx hy hx,
    pair_join_right hx hy hy,pair_symm μ Y X,one_mul,one_mul,one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
