module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input

/-! Words of windows of labels in several colour planes, item 11 of decay-vanish.md, section
four. An ordinary label has a colour vector, a double label a symmetric matrix without trace.
All windows have disjoint supports. `Colour` contracts an ordinary label with every other label,
so by iteration a word with ordinary labels is a sum of chains. In the plane of `i` and `j` the
label `Z` has the vector `(e i + I e j) / √2` and `U` the matrix `(e i + I e j) ⊗ (e i + I e j)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+}

/-- A window of ordinary labels with a colour vector, or of double labels with a matrix. -/
inductive Paint (N : ℕ+) where
  | leg (v : Fin N → ℂ) (f : Space → ℝ)
  | tensor (T : Matrix (Fin N) (Fin N) ℂ) (f : Space → ℝ)

/-- The monomials of the spin at a site. -/
def Paint.spin : Paint N → Spin N → ℂ
  | .leg v _, s => ∑ a, v a * (s.val a : ℂ)
  | .tensor T _, s => ∑ a, ∑ b, T a b * ((s.val a : ℂ) * s.val b)

def Paint.window : Paint N → Space → ℝ
  | .leg _ f => f
  | .tensor _ f => f

/-- The units are those of `Atom.value`. -/
def Paint.unit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : Paint N → ℝ
  | .leg _ _ => √(axial i j ν R) / √2
  | .tensor _ _ => double i j ν R

def Paint.value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ) (d : Paint N)
    (σ : SpinConfiguration N) : ℂ :=
  ((sample R L d.window).sum fun x r => (r : ℂ) * d.spin (σ x)) / d.unit i j ν R

/-- The mean of a word. -/
def paint (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (W : List (Paint N)) : ℂ := ∫ σ, (W.map fun d => d.value i j ν L R σ).prod ∂ν.toMeasure

/-- The matrix of a double label is symmetric and has no trace. -/
def Paint.Pure : Paint N → Prop
  | .leg _ _ => True
  | .tensor T _ => T.IsSymm ∧ T.trace = 0

/-- Continuous windows with pairwise disjoint compact supports in the box. -/
def Clean (L : ℕ) (W : List (Paint N)) : Prop :=
  (∀ d ∈ W, d.Pure ∧ Continuous d.window ∧ HasCompactSupport d.window ∧
    tsupport d.window ⊆ Metric.ball 0 L) ∧
    W.Pairwise fun d e => Disjoint (tsupport d.window) (tsupport e.window)

/-- The Newton potential of a window. -/
def newton (f : Space → ℝ) (x : Space) : ℝ := ∫ y, f y * ‖x - y‖⁻¹

/-- The contraction of an ordinary label with another label: a number, and with a double label
also the ordinary label at its place. -/
def Paint.contract (α : ℝ) (v : Fin N → ℂ) (f : Space → ℝ) : Paint N → ℂ × List (Paint N)
  | .leg w g => ((v ⬝ᵥ w) * (∫ x, g x * newton f x : ℝ), [])
  | .tensor T g => (α, [.leg (T.mulVec v) fun x => g x * newton f x])

/-- The contractions of an ordinary label with the labels of a word. -/
def pullings (α : ℝ) (v : Fin N → ℂ) (f : Space → ℝ) : List (Paint N) → List (ℂ × List (Paint N))
  | [] => []
  | d :: W => ((d.contract α v f).1,(d.contract α v f).2 ++ W) ::
      (pullings α v f W).map fun t => (t.1,d :: t.2)

/-- Output C2 in all colours: an ordinary label is the sum of its contractions. -/
def Colour (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (L : ℕ) (v : Fin N → ℂ) (f : Space → ℝ) (W : List (Paint N)), Clean L (.leg v f :: W) →
    Tendsto (fun R => paint i j ν L R (.leg v f :: W) -
      ((pullings (coefficient i j ν R) v f W).map fun t => t.1 * paint i j ν L R t.2).sum)
      atTop (𝓝 0)

/-- The two-point function of the double labels, output C2. The lower bound comes from reflection
positivity, so it is a statement about mirror images; for several points see `reserve`. -/
def Pinch (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ p q : Space, p ≠ q → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
    ((∃ a : Fin 3, ∀ l, l ≠ a → p l = q l) →
      2 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹ ^ 2 - η ≤ read i j ν [.pole true p,.pole false q] R) ∧
        read i j ν [.pole true p,.pole false q] R ≤ 4 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹ ^ 2 + η

/-- The entries of a label are at most `H`. -/
def Paint.Small (H : ℝ) : Paint N → Prop
  | .leg v f => (∀ a, ‖v a‖ ≤ H) ∧ ∀ x, |f x| ≤ H
  | .tensor T f => (∀ a b, ‖T a b‖ ≤ H) ∧ ∀ x, |f x| ≤ H

/-- The input of the Hölder inequality: all moments of a window are bounded, uniformly in
the window and in its colours. The windows need not be continuous. -/
def Moment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (L n : ℕ) (H : ℝ), ∃ (C : ℝ) (R₀ : ℕ), ∀ R ≥ R₀, ∀ d : Paint N, d.Pure → d.Small H →
    ∫ σ, ‖d.value i j ν L R σ‖ ^ n ∂ν.toMeasure ≤ C

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
