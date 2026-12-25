module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label

/-! The two statements on qualified radii used by tensor/apply.md from
twoplane/envelope.md (1), (6) and twoplane/regular.md (2). Both are proved in
the module `Growth` for every boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory
open Growth (table triple)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+}

/-- Two opposite double labels and two opposite ordinary labels at distances comparable
with a qualified radius. -/
def Separated (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ C₀ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, IsRecord (double i j ν) ρ C₀ R →
    ∀ y u v : Site, a * R ≤ radius y → a * R ≤ radius u → a * R ≤ radius v →
      a * R ≤ radius (y - u) → a * R ≤ radius (y - v) → a * R ≤ radius (u - v) →
        table i j ν {0,0,v} {y,y,u} ≤ C * (double i j ν R ^ 2 * axial i j ν R)

/-- The sites at distance at least `a * R` in the box of radius `L * R`. -/
def shell (a : ℝ) (L R : ℕ) : Finset Site := {x ∈ box (L * R) | a * R ≤ radius x}

/-- The lower bound for the averaged three-point function at a qualified radius. -/
def Average (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ C₀ : ℝ) : Prop :=
  ∃ (a c : ℝ) (L : ℕ), 0 < a ∧ 0 < c ∧ ∀ᶠ R : ℕ in atTop, IsRecord (double i j ν) ρ C₀ R →
    c * ((R:ℝ)^6 * double i j ν R * axial i j ν R) ≤
      ∑ p ∈ shell a L R ×ˢ shell a L R, triple i j ν 0 p.1 p.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
