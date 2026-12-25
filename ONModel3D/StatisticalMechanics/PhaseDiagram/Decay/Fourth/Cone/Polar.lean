module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Moment

/-! The connected sixth moment with two legs in one component and four in the
other, and its polarization in the two groups of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The connected sixth moment, when one component is even. -/
def six (L : Observable N →ₗ[ℝ] ℝ) (x y a b c d : Observable N) : ℝ :=
  L (x * y * (a * b * (c * d))) - L (x * y) * L (a * b * (c * d)) -
    (L (a * b) * L (x * y * (c * d)) + L (a * c) * L (x * y * (b * d)) +
      L (a * d) * L (x * y * (b * c)) + L (b * c) * L (x * y * (a * d)) +
      L (b * d) * L (x * y * (a * c)) + L (c * d) * L (x * y * (a * b))) +
    2 * L (x * y) * (L (a * b) * L (c * d) + L (a * c) * L (b * d) + L (a * d) * L (b * c))

variable (L : Observable N →ₗ[ℝ] ℝ)

theorem six_add (x x' y a : Observable N) :
    six L (x + x') y a a a a = six L x y a a a a + six L x' y a a a a := by
  simp only [six,add_mul,map_add]
  ring

theorem six_neg (x y a : Observable N) : six L (-x) y a a a a = -six L x y a a a a := by
  simp only [six,neg_mul,map_neg]
  ring

theorem six_comm (x y a : Observable N) : six L x y a a a a = six L y x a a a a := by
  simp only [six,mul_comm x y]

theorem six_double (x y a : Observable N) :
    six L (x+y) (x+y) a a a a + six L (x-y) (x-y) a a a a =
      2 * six L x x a a a a + 2 * six L y y a a a a := by
  rw [sub_eq_add_neg,six_add,six_add,six_comm L x,six_comm L y,six_comm L x (x + -y),
    six_neg,six_comm L y (x + -y)]
  simp only [six_add,six_neg,six_comm L x y]
  ring

theorem six_polar (x y a : Observable N) :
    six L (x+y) (x+y) a a a a - six L (x-y) (x-y) a a a a = 4 * six L x y a a a a := by
  rw [sub_eq_add_neg x y,six_add,six_add,six_comm L x (x+y),six_comm L y (x+y),
    six_comm L x (x + -y),six_neg,six_comm L y (x + -y)]
  simp only [six_add,six_neg,six_comm L y x]
  ring

/-- A combination of four legs. -/
def mix (a b c d : Observable N) (r s t : ℝ) : Observable N := a + r • b + s • c + t • d

theorem mix_apply (a b c d : Observable N) (r s t : ℝ) (σ : SpinConfiguration N) :
    mix a b c d r s t σ = a σ + r * b σ + s * c σ + t * d σ := rfl

theorem mix_square (p a b c d : Observable N) (r s t : ℝ) :
    L (p * (mix a b c d r s t * mix a b c d r s t)) =
      L (p * (a * a)) + r^2 * L (p * (b * b)) + s^2 * L (p * (c * c)) + t^2 * L (p * (d * d)) +
      2*r * L (p * (a * b)) + 2*s * L (p * (a * c)) + 2*t * L (p * (a * d)) +
      2*r*s * L (p * (b * c)) + 2*r*t * L (p * (b * d)) + 2*s*t * L (p * (c * d)) := by
  have h : p * (mix a b c d r s t * mix a b c d r s t) =
      p * (a * a) + r^2 • (p * (b * b)) + s^2 • (p * (c * c)) + t^2 • (p * (d * d)) +
      (2*r) • (p * (a * b)) + (2*s) • (p * (a * c)) + (2*t) • (p * (a * d)) +
      (2*r*s) • (p * (b * c)) + (2*r*t) • (p * (b * d)) + (2*s*t) • (p * (c * d)) := by
    ext σ
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,mix_apply]
    ring
  rw [h]
  simp only [map_add,map_smul,smul_eq_mul]

theorem mix_fourth (p a b c d : Observable N) :
    let q (r s t : ℝ) := L (p * (mix a b c d r s t * mix a b c d r s t *
      (mix a b c d r s t * mix a b c d r s t)))
    q 1 1 1 - q 1 1 (-1) - q 1 (-1) 1 - q (-1) 1 1 + q 1 (-1) (-1) + q (-1) 1 (-1) +
      q (-1) (-1) 1 - q (-1) (-1) (-1) = 192 * L (p * (a * b * (c * d))) := by
  intro q
  let w (r s t : ℝ) := p * (mix a b c d r s t * mix a b c d r s t *
      (mix a b c d r s t * mix a b c d r s t))
  have h : w 1 1 1 - w 1 1 (-1) - w 1 (-1) 1 - w (-1) 1 1 + w 1 (-1) (-1) + w (-1) 1 (-1) +
      w (-1) (-1) 1 - w (-1) (-1) (-1) = (192:ℝ) • (p * (a * b * (c * d))) := by
    ext σ
    simp only [w,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
      ContinuousMap.smul_apply,smul_eq_mul,mix_apply]
    ring
  have h' := congrArg L h
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at h'
  exact h'

/-- The polarization of the four equal legs. -/
theorem six_mix (x y a b c d : Observable N) :
    let q (r s t : ℝ) := six L x y (mix a b c d r s t) (mix a b c d r s t) (mix a b c d r s t)
      (mix a b c d r s t)
    q 1 1 1 - q 1 1 (-1) - q 1 (-1) 1 - q (-1) 1 1 + q 1 (-1) (-1) + q (-1) 1 (-1) +
      q (-1) (-1) 1 - q (-1) (-1) (-1) = 192 * six L x y a b c d := by
  intro q
  have h1 := mix_fourth L (x * y) a b c d
  have h2 := mix_fourth L 1 a b c d
  have h3 (r s t : ℝ) := mix_square L 1 a b c d r s t
  have h4 (r s t : ℝ) := mix_square L (x * y) a b c d r s t
  simp only [one_mul] at h1 h2 h3
  simp only [q,six,h3,h4]
  linear_combination h1 - L (x * y) * h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
