module

public import ONModel3D.Definition.Phase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The cubic O(N) ferromagnet in a homogeneous field

The field strength is the coefficient in the exponent, with no further factor
of inverse temperature. This specification is common to the
phase-selection and ordered fluctuation problems.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

variable {N : ℕ+}

/-- Tilt the original finite-volume law by the total spin along the unit axis
`e`. The boundary vectors enter the bond energy only. -/
def fieldExpectation (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (F : Pattern N Λ → ℝ) : ℝ :=
  let tilt := fun η : Pattern N Λ => Real.exp (h * ∑ i, ⟪e.val, (η i).val⟫_ℝ)
  finiteExpectation β Λ b (fun η => F η * tilt η) / finiteExpectation β Λ b tilt

/-- The Gibbs equations with external field `h e`. Tests may see exterior spins. -/
def IsFieldGibbs (β : ℝ) (e : Spin N) (h : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)),
    let read := fun σ : SpinConfiguration N => F (fun i => σ i.val)
    (∫ σ, read σ ∂ν.toMeasure) =
      ∫ σ, fieldExpectation β e h Λ (fun x => (σ x).val)
        (fun η => read (fillRegion Λ σ η)) ∂ν.toMeasure

/-- Weak convergence on every fixed window along the directed set of all
finite regions. The fill spin outside the region eventually leaves the test. -/
def IsFieldFreeLimit (β : ℝ) (e : Spin N) (h : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
    Tendsto (fun Λ : Finset Site =>
      fieldExpectation β e h Λ 0
        (fun η => F (fun i => fillRegion Λ (fun _ => e) η i.val))) atTop
      (𝓝 (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure))

/-- Transverse correlations have a finite exponential moment in graph distance,
as in the weighted rotation estimate for a fixed positive field. -/
def HasTransverseDecay (e : Spin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ y : Spin N, ⟪e.val, y.val⟫_ℝ = 0 →
    let K := fun x : Site =>
      ∫ σ, ⟪y.val, (σ 0).val⟫_ℝ * ⟪y.val, (σ x).val⟫_ℝ ∂ν.toMeasure
    (∀ x, 0 ≤ K x) ∧ Summable (fun x => Real.exp (c * ∑ i, |(x i : ℝ)|) * K x)

/-- The selected state at inverse temperature `β`, orientation `e` and strength
`h ≥ 0`. Its value at zero records the direction of approach. -/
abbrev StateFamily (N : ℕ+) : Type :=
  ℝ → Spin N → ℝ → ProbabilityMeasure (SpinConfiguration N)

/-- The common power estimates of the field-response draft at every zero of
the spontaneous magnetization. The two inverse temperatures may occur in either order. -/
def HasPowerBounds (ν : StateFamily N) (a b : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      (∀ e : Spin N, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        ⟪e.val, magnetization (ν β e h)⟫_ℝ ≤ C * h ^ a) ∧
      ∀ β' ∈ K, spontaneousMagnetization N β' ≤ C * |β' - β| ^ b

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
