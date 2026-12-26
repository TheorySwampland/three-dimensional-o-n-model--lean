module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Conditional

/-! Sum the single-site comparisons before normalizing the law of the
external data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (Distinct both)

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {D α β γ : ℝ}

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ} {f : Ω → V → ℝ}

theorem integrable_sum (hi : ∀ i, Integrable (fun x => W x * f x i) μ) :
    Integrable (fun x => W x * ∑ i, f x i) μ := by
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => hi i

theorem integral_sum (hi : ∀ i, Integrable (fun x => W x * f x i) μ) :
    (∫ x, W x * ∑ i, f x i ∂μ) = ∑ i, ∫ x, W x * f x i ∂μ := by
  simp only [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => hi i

end

variable [DecidableEq V] (ha : Distinct a b c d) (h : Network u v J D) (s : E → ℝ) (K : ℕ)
include ha h

theorem sum_budget {A F : (V → ℝ) → V → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hm : ∀ y, Box y → ∀ i, mass y (plus u v J s y) * A y i = F y i)
    (hi : ∀ i, Integrable (fun η => F (total a b c d η) i) (prior V N))
    (hn : ∀ y, Box y → ∀ i, 0 ≤ F y i)
    (he : ∀ y, Box y → ∀ i, (∫ x, F (Function.update y i (both a b c d x)) i ∂sphereLaw N) ≤
      ∫ x, budget u v J s (Function.update y i (both a b c d x)) i K α β γ ∂sphereLaw N) :
    let R := total (V := V) a b c d
    let W := weight a b c d u v J s
    (∫ η, W η * ∑ i, A (R η) i ∂prior V N) ≤ Real.exp (2*D) ^ 2 * (
      α * (∫ η, W η * ∑ i, shift u v J s (R η) i ∂prior V N) +
      β * (∫ η, W η * ∑ i, tailAvg u v J s (R η) i K ∂prior V N) +
      γ * ((Fintype.card V : ℝ) * ∫ η, W η ∂prior V N)) := by
  intro R W
  have hj (i : V) : Integrable (fun η => W η * A (R η) i) (prior V N) :=
    integrable_avg ha u v J s (F := fun y => F y i) (fun _ hy => hm _ hy i) (hi i)
  have hb (i) := compare_budget ha h s i K (A := fun y => A y i) (F := fun y => F y i)
    hα hβ hγ (fun _ hy => hm _ hy i) (hi i) (fun _ hy => hn _ hy i) (fun _ hy => he _ hy i)
  rw [integral_sum hj, integral_sum (f := fun η i => shift u v J s (R η) i)
    (integrable_shift ha h s), integral_sum (f := fun η i => tailAvg u v J s (R η) i K)
    (fun i => integrable_tail ha h s i K)]
  refine (sum_le_sum (s := univ) (fun i _ => hb i)).trans_eq ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_left_comm (Fintype.card V : ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
