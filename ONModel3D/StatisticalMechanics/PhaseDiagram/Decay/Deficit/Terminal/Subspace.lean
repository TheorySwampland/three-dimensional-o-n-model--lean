module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Frequency

/-! Input from the mixed projection. The domains include room to translate every slot forward,
as required by slow/translate.md. The initial time is included even for a negative mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {N : ℕ+} {K m R r : ℕ} {S : Finset Site}

/-- Width of the ordinary region, in lattice units. -/
def length (A : ℝ) (R r : ℕ) : ℝ := (R:ℝ) * (r:ℝ)^(2-A)

/-- A slot in the enlarged region, ordinary unless marked exceptional. -/
def zone (A : ℝ) (R r : ℕ) (p : ℤ) (exception : Prop) : Finset Site := by
  classical
  exact (front₀ p 0 (R/2) R).filter fun x =>
    |x 1| ≤ R ∧ |x 2| ≤ R ∧ (p:ℝ) + gap A R r / 16 ≤ x 0 ∧
      (if exception then p + 2 * length A R r ≤ (x 0:ℝ) else (x 0:ℝ) ≤ p + 4 * length A R r)

/-- Correcting by all zero-field cumulants after subtracting an additional linear term. -/
def shifted {V Ω ι : Type} [Fintype ι] [DecidableEq ι] (E : (Ω → ℝ) → ℝ)
    (Q : V → Ω → ℝ) (u : V → ℝ) (x : ι → V) : Ω → ℝ :=
  Tensor.corrected (Tensor.cumulant E fun a => Q (x a)) fun a σ => Q (x a) σ - u (x a)

/-- Equation (3) of slow/fold.md on the enlarged regions. -/
def Projected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r : ℕ) (p : ℤ) (C : ℝ)
    (E F : (SpinConfiguration N → ℝ) → ℝ) : Prop :=
  let Q := signalAt i j ν R
  ∀ k, 1 ≤ k → k ≤ 2*r → ∀ T : Finset (Fin k),
    Real.sqrt (∑ x ∈ Fintype.piFinset (fun a => zone A R r p (a ∈ T)),
      F (shifted (state ν.toMeasure) Q (fun x => E (Q x)) x) ^ 2) ≤
        (r:ℝ)^(0.30 * k + 0.002 * r + C * T.card)

/-- The times of the segment, including the right endpoint after the last report.
The degenerate segment at time zero is allowed. -/
structure Short (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (D : ℝ)
    (R r : ℕ) (p : ℤ) (a b : ℕ) : Prop where
  behind : ∀ k : Fin K, k.val < b → (P.site k).val 0 ≤ p
  span : (a = 0 ∧ b = 0) ∨ ∃ l k : Fin K, a = l.val ∧ b = k.val + 1 ∧ l ≤ k ∧
    time step k - time step l ≤ (r:ℝ)^(-D) * R

/-- The test selected at one mirror. The event itself is fixed at the end of the
segment. An independent set of exceptional records accounts for the simultaneous
estimate over all times and orders. -/
def Project (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Protocol ↥S K) (A δ B C : ℝ) (R r : ℕ) (p : ℤ) (a b : ℕ) : Prop :=
  let q := signal i j S
  let μ := ν.toMeasure
  ∃ (ζ : Record K → SpinConfiguration N → ℝ) (bad : Record K → ℝ),
    (∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1) ∧ (∀ ξ, Measurable[past N p] (ζ ξ)) ∧
    (∀ σ, Known b fun ξ => ζ ξ σ) ∧
    P.total q μ (fun ξ σ => 1 - ζ ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
    (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧ P.mean q μ bad ≤ (r:ℝ)^(-B) ∧
    ∀ ξ, bad ξ = 0 → ∀ l : ℕ, a ≤ l → l ≤ b →
      Projected i j ν A R r p C (fun F => P.cond q μ l (fun _ => F) ξ)
        (fun F => P.cond q μ l (fun ξ' σ => ζ ξ' σ * F σ) ξ)

/-- Uniform version of the mixed estimate after the change of coordinates, through
slow/fold.md (3). -/
def Subspace (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ δ > (0:ℝ), ∀ γ > (0:ℝ), ∃ D ≥ (0:ℝ), ∃ η₁ > 0,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c C : ℝ, 0 < c → ∀ B : ℝ, ∃ C' : ℝ,
    ∃ r₀ : ℕ, Late i j ν η C₀ fun R => ∀ r ≥ r₀, r ≤ lastOrder A R →
      ∀ (s w τ : ℝ), 0 < s → s ≤ 1 → 0 < w → w ≤ 1/8 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Protocol ↥(slab s w R) K)
          (step : ↥(slab s w R) × Fin m ≃ Fin K), (r:ℝ)^D ≤ m →
          Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
          ∀ (p : ℤ) (a b : ℕ), Possible (slab s w R) A R r p → Short P step D R r p a b →
            Project i j ν P A δ B C' R r p a b

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
