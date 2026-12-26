module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Moment

/-! One tag for each monomial. The half representing the exponent vector d
has d i marks in the tube of scale i and a single distinguished root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open Fat
open scoped Classical ENNReal Topology

variable {k : ℕ}

/-- The markers for a monomial, in addition to its root. -/
abbrev Leaves (d : Fin k →₀ ℕ) := Σ i : Fin k, Fin (d i)

/-- Place all copies of the same variable in the same tube. The level assigned to
the root is immaterial. -/
def tag (hk : 0 < k) (d : Fin k →₀ ℕ) : Tag k where
  Mark := Option (Leaves d)
  scale
    | none => ⟨0, hk⟩
    | some u => u.1
  root := none

theorem card_tag (hk : 0 < k) (d : Fin k →₀ ℕ) :
    Fintype.card (tag hk d).Mark = (∑ i, d i) + 1 := by
  change Fintype.card (Option (Σ i : Fin k, Fin (d i))) = _
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]

theorem card_single (hk : 0 < k) (i : Fin k) (p : ℕ) :
    Fintype.card ((tag hk (Finsupp.single i p)).Mark ⊕ (tag hk 0).Mark) = p + 2 ∧
    Fintype.card ((tag hk 0).Mark ⊕ (tag hk (Finsupp.single i p)).Mark) = p + 2 := by
  simp [Fintype.card_sum, card_tag, Finsupp.single_apply]
  omega

theorem tag_fibre (hk : 0 < k) (d : Fin k →₀ ℕ) (i : Fin k) :
    (Mass.fibre (tag hk d).scale (univ.erase (tag hk d).root) i).card = d i := by
  let u : Fin (d i) → (tag hk d).Mark := fun j => some ⟨i, j⟩
  rw [← Fintype.card_fin (d i), ← card_univ]
  symm
  refine card_bij (fun j _ => u j) ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by simp [u, tag], mem_univ _⟩, rfl⟩
  · intro j _ l _ h
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
  · rintro (_ | ⟨l, j⟩) hv
    · exact False.elim ((mem_erase.mp (mem_filter.mp hv).1).1 rfl)
    · have h : l = i := (mem_filter.mp hv).2
      subst l
      exact ⟨j, mem_univ _, rfl⟩

theorem tag_score (hk : 0 < k) (d : Fin k →₀ ℕ) : (tag hk d).score =
    ∏ i, ((d i + 1).factorial : ℝ) := by
  rw [Tag.score, Mass.sided_eq (subset_univ _), Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [tag_fibre]

theorem polynomial_score (hk : 0 < k) (P : MvPolynomial (Fin k) ℝ) :
    score P.support P.coeff (tag hk) = ∫ y, MvPolynomial.eval y P ∂chain k := by
  simp only [score, tag_score, (eval_chain P).2]

theorem powers_zero (y : Fin k → ℝ) : powers 0 y = 1 := by simp [powers]

theorem powers_single (i : Fin k) (p : ℕ) (y : Fin k → ℝ) :
    powers (Finsupp.single i p) y = y i ^ p := by
  rw [powers, ← Finsupp.prod_fintype (Finsupp.single i p) (fun j n => y j ^ n) (by simp)]
  exact Finsupp.prod_single_index (by simp)

variable {α : ℝ} {H : ℕ → ℝ} {D b g₀ : ℕ} {U : Finset Cell}

/-- The mass of the circle through the monomials of both sides. -/
def entry (T : Soup α H D b) (g₀ : ℕ) (U : Finset Cell) (hk : 0 < k)
    (t : Run) (d d' : Fin k →₀ ℕ) : ℝ := complete T g₀ U (tag hk d) (tag hk d') t

/-- The polynomial lower bound in the limit of the lattice. -/
theorem entry_lower (T : Soup α H D b) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (hX : 0 < (core_square g₀ U).toReal) (hk : 0 < k) (P : MvPolynomial (Fin k) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, (∫ y, MvPolynomial.eval y P ∂chain k) ^ 2 *
        (α ^ 2 * (core_square g₀ U).toReal) ≤
      (∑ d ∈ P.support, ∑ d' ∈ P.support, P.coeff d * P.coeff d' * entry T g₀ U hk t d d') + ε := by
  rw [← polynomial_score hk P, mul_left_comm, ← mul_assoc]
  exact score_le_complete T hb hU hX P.support P.coeff (tag hk) hε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
