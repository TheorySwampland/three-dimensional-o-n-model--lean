module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Degree
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.MeasureTheory.Group.Integral

/-! Differentiation along a simultaneous rotation on the product of circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V : Type} {D : V → ℝ} {p : XY.Charge V} {n : ℝ}

def turn (D : V → ℝ) (t : ℝ) (θ : V → Circle) : V → Circle :=
  (fun i => Circle.exp (D i * t)) * θ

theorem turn_zero (D : V → ℝ) (θ : V → Circle) : turn D 0 θ = θ := by
  funext i
  simp [turn]

theorem continuous_turn (D : V → ℝ) : Continuous (Function.uncurry (turn D)) :=
  continuous_pi fun i =>
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)

theorem Degree.apply_turn (hp : Degree D p n) (t : ℝ) (θ : V → Circle) :
    p (turn D t θ) = Circle.exp (n * t) * p θ := by
  rw [Word.turn, map_mul, hp t]

theorem Degree.hasDerivAt_re (hp : Degree D p n) (t : ℝ) (θ : V → Circle) :
    HasDerivAt (fun s => XY.re (p (turn D s θ))) (-n * XY.im (p (turn D t θ))) t := by
  simp only [hp.apply_turn]
  refine ((Large.Plane.hasDerivAt_re (n * t) (p θ)).scomp t
    ((hasDerivAt_id t).const_mul n)).congr_deriv ?_
  rw [smul_eq_mul, mul_one, mul_neg, neg_mul]

theorem Degree.hasDerivAt_im (hp : Degree D p n) (t : ℝ) (θ : V → Circle) :
    HasDerivAt (fun s => XY.im (p (turn D s θ))) (n * XY.re (p (turn D t θ))) t := by
  simp only [hp.apply_turn]
  refine ((Large.Plane.hasDerivAt_im (n * t) (p θ)).scomp t
    ((hasDerivAt_id t).const_mul n)).congr_deriv ?_
  rw [smul_eq_mul, mul_one]

theorem turn_integral [Fintype V] (D : V → ℝ) {F G : (V → Circle) → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t θ, HasDerivAt (fun s => F (turn D s θ)) (G (turn D t θ)) t) :
    (∫ θ, G θ ∂XY.product V) = 0 := by
  have h := Infrared.hasDerivAt_integral_compact (μ := XY.product V)
    (fun t θ => F (turn D t θ)) (fun t θ => G (turn D t θ))
    (fun t => hF.comp ((continuous_turn D).comp (continuous_const.prodMk continuous_id)))
    (hG.comp (continuous_turn D)) hd 0
  have he (t : ℝ) : (∫ θ, F (turn D t θ) ∂XY.product V) = ∫ θ, F θ ∂XY.product V :=
    integral_mul_left_eq_self (μ := XY.product V) F (fun i => Circle.exp (D i * t))
  simp only [he, turn_zero] at h
  exact h.unique (hasDerivAt_const _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
