module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Predict
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Still
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition

/-! The four statements from which the second charge is almost constant on a still interval.
`Remainder` compares a double label with a bounded function of it under two far legs, by the
real colour cut, arrival/remote.md (4). `Domination` is the positivity of arrival/project.md
(3), (4) with its frames. `Near` is the strong prediction at single outer points,
arrival/flux.md (1), and `Settle` the convergence of the tables with two far legs on a still
interval, by the real roots of arrival/triple.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window windowed two unit)
open Ratio (IsLocal IsSource against wave)
open Ratio.Far (level)
open Tensor (point)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped InnerProductSpace

variable {N : ℕ+}

/-- The real part of two far legs of equal sign. -/
def far (i j : Fin N) (w w' : Window) (σ : SpinConfiguration N) : ℝ :=
  (window i j w σ * window i j w' σ).re

/-- The real part of the weighted double labels. -/
def twin (i j : Fin N) (B : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ B, v x * (coord i j (σ x) ^ 2).re

/-- The sine of the double label differs from the double label by its third moment. -/
def Remainder (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Finset Site) (v : Site → ℝ) (w w' : Window) (t : ℝ), (∀ x, 0 ≤ v x) →
    0 ≤ w → 0 ≤ w' →
      |∫ σ, (t * twin i j B v σ - Real.sin (t * twin i j B v σ)) * far i j w w' σ ∂ν.toMeasure| ≤
        C * |t| ^ 3 * ∫ σ, twin i j B v σ ^ 3 * far i j w w' σ ∂ν.toMeasure

/-- A bilinear reading of the spins of a finite set along two directions. -/
def quad (B : Finset Site) (c : Site → Site → ℝ) (u v : SpinSpace N) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ B, ∑ y ∈ B, c x y * (⟪u, (σ x).val⟫_ℝ * ⟪v, (σ y).val⟫_ℝ)

/-- One component of the prediction of a window from the spins of a box. -/
def predict (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) (w : Window) (k : Fin N) :
    SpinConfiguration N → ℝ :=
  ν.toMeasure[fun σ => w.sum fun x a => a * (σ x).val k |
    MeasurableSpace.comap (look r) inferInstance]

/-- A bounded observable of a box which is small where the traceless part of one bilinear
reading is small pairs with two far legs like the squares of their predictions. -/
def Domination (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (c : Site → Site → ℝ) (g : SpinConfiguration N → ℝ) (w w' : Window)
    (θ : ℝ), (∀ x y, c x y = c y x) → Continuous g →
    (∀ σ τ, Set.EqOn σ τ (box r : Set Site) → g σ = g τ) → 0 ≤ w → 0 ≤ w' →
    (∀ x ∈ w.support, x ∉ box r) → (∀ x ∈ w'.support, x ∉ box r) →
    (∀ σ, |g σ| ≤ min 1 |quad (box r) c (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) σ -
      quad (box r) c (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) σ|) →
    (∀ (u v : SpinSpace N) (k : Fin N), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      ∫ σ, min 1 |quad (box r) c u v σ| *
        (predict ν r w k σ ^ 2 + predict ν r w' k σ ^ 2) ∂ν.toMeasure ≤ θ) →
    |∫ σ, g σ * far i j w w' σ ∂ν.toMeasure| ≤ C * θ

/-- A single far spin is read by a box like the Laplace window at its scale. -/
def Near (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a b ε : ℝ, 0 < a → 0 < ε → ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
    ∀ U : SpinConfiguration N → ℂ, IsLocal i j U (2 ^ m) → ∀ y : Site,
      a ≤ ‖point (2 ^ n) y‖ → ‖point (2 ^ n) y‖ ≤ b →
        |against i j ν U (unit y) - charge i j 1 ν y / two i j ν (unit 0) (wave n) *
          against i j ν U (wave n)| ≤ ε * √(2 ^ m * square ν U) / 2 ^ n

/-- On a still interval every table with two far legs converges to its value with the legs
at the start of the interval. The inner windows lie in the box of the sources in `Still` and
are bounded in the units of the scale. -/
def Settle (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (k : ℕ) (H ε : ℝ), 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
    Combine.Still i j ν κ m n → ∀ P Q : Multiset Window, P.card = k + 2 → Q.card = k →
      (∀ f ∈ P + Q, 0 ≤ f ∧ f.support ⊆ box (2 ^ m / 1000) ∧ ∀ x, f x ≤ H / 8 ^ m) →
        |windowed i j ν P (Q + {wave n, wave n}) - windowed i j ν P (Q + {wave (m + M), wave (m + M)})| ≤
          ε / 2 ^ (m * k)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
