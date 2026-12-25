module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Still
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! The statements of the module `Far` for the modules `Backward` and `Selector`.

`TwoLeg` is the statement on two far legs for the module `Backward`, arrival/ratio.md and
arrival/square.md (2), in the range in which it is used there: the interval between the two
scales is still. The outer windows are the bounded windows of a shell, without smoothness,
and both far legs read the same window.

`Capacity` is the upper half of the capacity formula of steep/capacity.md (1) for the module
`Selector`, with an arbitrary extension of the potential in place of the projection in the
energy space. A cutoff `Real.smoothTransition` of the logarithm of the distance to an axis is
smooth and constant near a thin tube around it, so it belongs to the admissible class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Duration (windowed)
open Combine (IsShell)
open Chain (sample)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+}

/-- Two far legs from one outer window meet two inner windows as if they were
independent, at the end of a still interval. The inner
windows have the weights `φ (x / R) / R ^ 3`, and the outer one has the response one. -/
def TwoLeg (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (a b C : ℝ), 0 < a → ∀ (L : ℕ) (φ ψ : Space → ℝ), Continuous φ → Continuous ψ →
    tsupport φ ⊆ Metric.ball 0 L → tsupport ψ ⊆ Metric.ball 0 L → ∀ ε : ℝ, 0 < ε →
      ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
        Combine.Still i j ν κ m n → ∀ h, IsShell i j ν a b C (2 ^ n) h →
          |windowed i j ν {sample (2 ^ m) L φ, sample (2 ^ m) L ψ} {h, h} / 2 -
            (∫ x, φ x) * ∫ x, ψ x| ≤ ε

/-- The prediction of a spin near `R y` from all spins of `R B`, for a closed coordinate box
`B` and a point `y` outside, has at most the energy of any function of class `C ^ 2` with
compact support that is equal to the Newton potential of `y` near `B`. The finite set `S`
is any set of sites in `R B`. -/
def Capacity (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (l u : Fin 3 → ℝ) (y : Space) (ψ : Space → ℝ) (O : Set Space), IsOpen O →
    {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O → ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    y ∉ closure O → (∀ x ∈ O, ψ x = ‖x - y‖⁻¹) → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ S : Finset Site, (∀ x ∈ S, ∀ k, l k ≤ point R x k ∧ point R x k ≤ u k) →
        ∫ σ, ‖(ν.toMeasure[fun σ => coord i j (σ (corner R y)) |
          MeasurableSpace.comap (fun (σ : SpinConfiguration N) (x : {x // x ∈ S}) => σ x.1)
            inferInstance]) σ‖ ^ 2 ∂ν.toMeasure ≤
          axial i j ν R * ((4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
