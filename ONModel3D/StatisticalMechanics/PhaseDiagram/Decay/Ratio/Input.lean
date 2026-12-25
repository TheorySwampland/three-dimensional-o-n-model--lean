module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition

/-! The statements used by summable/triangle.md from other pages, for one state.
`Positive` is the positivity of summable/average.md, `Transfer` is
reconnect/flux.md with reconnect/prefix.md and continuity/prediction.md,
`Single` the single step of summable/interval.md (2) with reconnect/flux.md (2),
`Hilbert` is arrival/hilbert.md (1), and `Drop` the reading of
summable/loss.md (3), which uses arrival/ratio.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Filter MeasureTheory Finset
open Duration (Window window windowed two)
open QuantumFieldTheory.SpinField

variable {N : ℕ+}

/-- The defect of a nonnegative source is a positive form in real windows. -/
def Positive (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ p f : Window, 0 ≤ p → 0 ≤ defect i j ν p f f

/-- The costs of the scales: `μ` is the cost of a step and `e` the squared error of
replacing the Laplace window by the transverse flux. -/
structure IsCost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (μ e : ℕ → ℝ) :
    Prop where
  error : ∀ l, 0 ≤ e l
  left : ∀ l, e l ≤ μ l
  right : ∀ l, e (l + 1) ≤ μ l
  drop : ∀ l, Radial.flux (charge i j 1 ν) l - Radial.flux (charge i j 1 ν) (l + 1) ≤ μ l
  antitone : Antitone (Radial.flux (charge i j 1 ν))
  summable : Summable μ

/-- A continuous observable of the spins in a box that carries one unit of the charge
of the plane `(i, j)`. -/
structure IsLocal (i j : Fin N) (U : SpinConfiguration N → ℂ) (r : ℕ) : Prop where
  continuous : Continuous U
  locality : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → U σ = U τ
  charge : ∀ (h : i ≠ j) (s : ℝ) (σ : SpinConfiguration N),
    U (Critical.rotate (Critical.planeRotation h s) σ) =
      Complex.exp (↑(-s) * Complex.I) * U σ

/-- A local observable of charge one with small reflected squares at one distance has a
small flux at all larger scales, and its reading of a Laplace window is that flux. -/
def Transfer (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (e : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) →
    ∀ l, m + 4 ≤ l →
      let B := sixfold ν U (2 ^ (m + 2))
      0 ≤ Radial.flux (own ν U) l ∧ Radial.flux (own ν U) l ≤ C * B ∧
      Radial.flux (own ν U) (l + 1) ≤ Radial.flux (own ν U) l ∧
      (Radial.flux (signal i j ν U) l - Radial.flux (signal i j ν U) (l + 1)) ^ 2 ≤
        (Radial.flux (own ν U) l - Radial.flux (own ν U) (l + 1)) *
          (Radial.flux (charge i j 1 ν) l - Radial.flux (charge i j 1 ν) (l + 1)) ∧
      (against i j ν U (wave l) - Radial.flux (signal i j ν U) l) ^ 2 ≤ C * B * e l

/-- One step, and the ordinary two-point function of a chain of steps. -/
def Single (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (μ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Window) (a : ℕ), IsSource p (2 ^ a / 1000) →
    (∀ l, a ≤ l → defect i j ν p (step l) (step l) ≤ C * μ l) ∧
    ∀ b, a ≤ b → two i j ν p (wave b - wave a) ^ 2 ≤ C * ∑ l ∈ Ico a b, μ l

/-- The Hilbert–Schmidt bound for the reflected readings, with the trace written over
an arbitrary orthonormal family of combinations. -/
def Hilbert (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ K : ℝ, ∃ C α : ℝ, 0 < α ∧ 1 ≤ C ∧ ∀ (p : Window) (b n m q : ℕ) (d : ℕ → Window)
    (c : ℕ → ℕ → ℝ) (ε : ℝ), 1 ≤ b → IsSource p b → 0 < ε → C * b ≤ 2 ^ q →
    (∀ l < n, (d l).support ⊆ box b ∧ (d l).sum (fun _ a => |a|) ≤ K * b ∧
      two i j ν p ((d l).mapRange (fun a => |a|) abs_zero) ≤ K) →
    (∀ k < m, ∀ l < m, defect i j ν p (∑ t ∈ range n, c k t • d t) (∑ t ∈ range n, c l t • d t) +
      ε * ∑ t ∈ range n, c k t * c l t = if k = l then 1 else 0) →
    ∑ k ∈ range m, sixfold ν (word i j ν p (∑ t ∈ range n, c k t • d t)) (2 ^ q) ≤
      C * (1 + n ^ 2 / ε * ((b : ℝ) / 2 ^ q) ^ α)

/-- A late interval on which the second charge halves has a defect bounded below. -/
def Drop (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ a : ℕ in atTop, ∀ b, a < b →
    relative i j ν b ≤ relative i j ν a / 2 → ∃ p, IsSource p (2 ^ a / 1000) ∧
      κ ≤ defect i j ν p (wave b - wave a) (wave b - wave a) + two i j ν p (wave b - wave a) ^ 2

/-- The elementary size of the steps against a source near the origin. -/
def Moderate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ K : ℝ, ∀ (p : Window) (a l : ℕ), IsSource p (2 ^ a / 1000) → a ≤ l →
    (step l).support ⊆ box (2 ^ (l + 3)) ∧ (step l).sum (fun _ a => |a|) ≤ K * 2 ^ (l + 3) ∧
      two i j ν p ((step l).mapRange (fun a => |a|) abs_zero) ≤ K

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
