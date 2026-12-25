module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace

/-! Asymptotically Gaussian sequences of scales with the Newton kernel, the
hypothesis of non-gaussianity/tensor/apply.md in the form left by
summable/tower.md: along the given radii the ordinary two-point function has
the Newton limit uniformly in each annulus and the fourth cumulants of all
bounded windows are negligible. No statement about other scales is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory
open Growth (table triple)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+}

/-- The site `x` in units of the radius `R`. -/
def point (R : ℕ) (x : Site) : Space := WithLp.toLp 2 fun k => (x k : ℝ) / R

/-- The ordinary two-point function converges to the Newton kernel. -/
def IsNewtonian (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ → ℕ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → 0 < ε → ∀ᶠ n in atTop, ∀ x : Site,
    a ≤ ‖point (R n) x‖ → ‖point (R n) x‖ ≤ b →
      |charge i j 1 ν x / axial i j ν (R n) - ‖point (R n) x‖⁻¹| ≤ ε

/-- The part of the four-point function not given by the two contractions. -/
def cumulant (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (u v x y : Site) : ℝ :=
  table i j ν {u,v} {x,y} - charge i j 1 ν (x-u) * charge i j 1 ν (y-v) -
    charge i j 1 ν (y-u) * charge i j 1 ν (x-v)

/-- The four-point function of bounded windows tends to its Wick value. -/
def IsWick (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ → ℕ) : Prop :=
  ∀ (L : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ f g h k : Site → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) → (∀ x, |k x| ≤ 1) →
      |∑ u ∈ box (L * R n), ∑ v ∈ box (L * R n), ∑ x ∈ box (L * R n), ∑ y ∈ box (L * R n),
        f u * g v * h x * k y * cumulant i j ν u v x y| ≤ ε * ((R n)^6 * axial i j ν (R n))^2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
