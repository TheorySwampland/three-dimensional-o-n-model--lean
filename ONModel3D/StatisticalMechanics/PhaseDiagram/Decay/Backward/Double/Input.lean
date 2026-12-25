module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window

/-! The far legs of a shell window against observables of an inner box, the input of the
independence of two double labels besides the replacement `Far.Replace` of the double labels
by squares of smoothed ordinary ones and the moments `Duration.DoubleMoment` of the second
charge. The conditional mean of `conj (z W) ^ k` given the inner box is the `k`-th power of
the prediction, of size `axial (2 ^ m) ^ (- k / 2)` in `L⁴`, arrival/flux.md (1) and
arrival/remote.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory
open Duration (window)
open Combine (IsShell)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+}

/-- A combination of double labels and of squares of translates of one smoothing window. -/
def charged (i j : Fin N) (B : Finset Site) (α β : Site → ℂ) (φ : Duration.Window)
    (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ B, (α x * coord i j (σ x) ^ 2 + β x * window i j (Ratio.Trace.slide x φ) σ ^ 2)

/-- Two or four far legs of a shell window read against such combinations of an inner box are
bounded by the `L⁴` norm of the first and the `L²` norm of the second combination. -/
def FarMoment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ L : ℕ, ∃ K : ℝ, ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, ∀ W, IsShell i j ν a b C (2 ^ n) W →
    ∀ (B : Finset Site) (φ : Duration.Window) (α β α' β' : Site → ℂ), B ⊆ box (L * 2 ^ m) →
      0 ≤ φ → φ.support ⊆ box (L * 2 ^ m) →
      ‖∫ σ, charged i j B α' β' φ σ * conj (window i j W σ) ^ 2 ∂ν.toMeasure‖ ^ 4 ≤
          K * (∫ σ, ‖charged i j B α' β' φ σ‖ ^ 2 ∂ν.toMeasure) ^ 2 / axial i j ν (2 ^ m) ^ 4 ∧
        ‖∫ σ, charged i j B α β φ σ * charged i j B α' β' φ σ * conj (window i j W σ) ^ 4
            ∂ν.toMeasure‖ ^ 4 ≤
          K * (∫ σ, ‖charged i j B α β φ σ‖ ^ 4 ∂ν.toMeasure) *
            (∫ σ, ‖charged i j B α' β' φ σ‖ ^ 2 ∂ν.toMeasure) ^ 2 / axial i j ν (2 ^ m) ^ 8

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
