module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Reduce
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Product

/-! Splitting the fixed-depth moment by the number of tangentially isolated labels, deficit-mirror.md, L10 and L11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
variable {N : ℕ+} {f n B : ℕ}

/-- The first endpoint determines the code used in the isolation test. -/
def anchor (p : ℤ) (W : ℕ) (z : Tag f n → Mark) : Tag f n → Site :=
  fun e => Box.index p W (z e).1

/-- The normal coordinate is ignored. Either tangential axis may witness isolation. -/
def isolated (τ X : ℝ) (D : Finset (Tag f n)) (u : Tag f n → Site) : Finset (Tag f n) :=
  D.filter fun i => ∃ c : Fin 3, c ≠ 0 ∧
    ∀ j ∈ D, j ≠ i → X^τ ≤ |(u i c:ℝ) - u j c|

namespace Layout

variable (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
  (R K W : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n)) (τ : ℝ) (q : ℕ)

/-- Few labels are isolated. -/
def crowded : ℝ :=
  ∑ z ∈ sample (A.domain K r) D with q * #(isolated τ (R/W:ℝ) D (anchor A.p W z)) < #D,
    (∏ e ∈ D, A.coeff r e (z e)) * connected i j ν R A.p (A.w ∘ r) z D

/-- Many labels are isolated. -/
def sparse : ℝ :=
  ∑ z ∈ sample (A.domain K r) D with #D ≤ q * #(isolated τ (R/W:ℝ) D (anchor A.p W z)),
    (∏ e ∈ D, A.coeff r e (z e)) * connected i j ν R A.p (A.w ∘ r) z D

theorem cases_eq :
    A.block i j ν R K r D = A.crowded i j ν R K W r D τ q + A.sparse i j ν R K W r D τ q := by
  unfold block contribution weighted crowded sparse
  simpa only [not_lt] using
    (sum_filter_add_sum_filter_not (sample (A.domain K r) D)
      (fun z => q * #(isolated τ (R/W:ℝ) D (anchor A.p W z)) < #D)
      fun z => (∏ e ∈ D, A.coeff r e (z e)) * connected i j ν R A.p (A.w ∘ r) z D).symm

end Layout

/-- The two-dimensional estimate on components with few isolated labels. -/
def WeakEstimate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ τ > (0:ℝ), ∃ q ≥ (8:ℕ), ∃ q' ≥ (1000:ℕ), ∃ κ > (0:ℝ), ∃ s > (0:ℝ), s ≤ 1 ∧
    ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ η₁ > (0:ℝ), ∀ K : ℕ, 0 < K →
      ∀ ε : ℝ, 0 < ε → ε ≤ s → ∀ k : ℕ, 0 < k → ∀ b : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ : ℝ, ∃ P ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R =>
        ∀ g W : ℕ, N₀ * W ≤ R → Rough.Scales g W R s →
          ∀ B f n : ℕ, ((f+n:ℕ):ℝ) ≤ (R/W:ℝ)^κ → ∀ A : Layout B f, A.Good g W R k K ε b →
            ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), 2 < #D → q' * #(D ∩ A.except n) < #D →
              |A.crowded i j ν R K W r D τ q| ≤ allowance C δ (R/W)
                (P * (R/W:ℝ)^(C*(ε+η))) ((R/W:ℝ)^C) #D #(D ∩ A.except n)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
