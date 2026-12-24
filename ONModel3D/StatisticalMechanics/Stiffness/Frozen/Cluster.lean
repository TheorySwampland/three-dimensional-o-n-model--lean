module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Wiring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The covariance of two signs is the mass of the open edge sets which do
not join one of them to the exterior. The mass that the component of the
exterior avoids a set is at most twice the probability that two independent
configurations have nonpositive weighted overlap there,
continuity/scalar-variance/finite.md (3)–(5) for arbitrary couplings and
nonnegative fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*}

namespace Wiring

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The finite Gibbs probability of one configuration. -/
def chance (G : Wiring V E) (J : E → ℝ) (η : V → Bool) : ℝ :=
  boltzmann Finset.univ G.term J η / numerator Finset.univ G.term J 0

/-- The finite Gibbs expectation. -/
def mean (G : Wiring V E) (J : E → ℝ) (F : (V → Bool) → ℝ) : ℝ := ∑ η, F η * G.chance J η

/-- The probability that two independent configurations have a nonpositive
weighted overlap on `U`. -/
def mismatch (G : Wiring V E) (J : E → ℝ) (U : Finset V) (w : V → ℝ) : ℝ :=
  ∑ σ, ∑ τ, (if (∑ x ∈ U, w x * (signAt σ (some x) * signAt τ (some x))) ≤ 0 then (1:ℝ) else 0) *
    (G.chance J σ * G.chance J τ)

/-- The mass of a set of open edges, with sources at `x` and `y`. -/
def openMass (G : Wiring V E) (J : E → ℝ) (x y : V) (S : Set (E → Bool)) : ℝ :=
  ∑ o with o ∈ S, unionWeight G.term J (spot (some x) + spot (some y)) o / (closed G.term J)^2

variable {G : Wiring V E} {J : E → ℝ} {x y : V}

theorem chance_pos (G : Wiring V E) (J : E → ℝ) (η : V → Bool) : 0 < G.chance J η :=
  div_pos (Real.exp_pos _) (partition_pos _ _ _)

theorem sum_chance (G : Wiring V E) (J : E → ℝ) : ∑ η, G.chance J η = 1 := by
  simp only [chance, ← Finset.sum_div]
  have h : (∑ η, boltzmann Finset.univ G.term J η) = numerator Finset.univ G.term J 0 := by
    simp only [numerator, monomial_zero, mul_one]
  rw [h]
  exact div_self (partition_pos _ _ _).ne'

theorem expectation_eq (G : Wiring V E) (J : E → ℝ) (p : V → ℕ) :
    expectation Finset.univ G.term J p = G.mean J (monomial p) := by
  rw [expectation, numerator, Finset.sum_div]
  exact Finset.sum_congr rfl fun η _ => by rw [chance, mul_comm, mul_div_assoc]

theorem openMass_mono (hJ : ∀ e, 0 ≤ J e) (x y : V) {A B : Set (E → Bool)} (h : A ⊆ B) :
    G.openMass J x y A ≤ G.openMass J x y B :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ho => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp ho).2⟩)
    fun _ _ _ => div_nonneg (unionWeight_nonneg hJ _ _) (sq_nonneg _)

theorem openMass_nonneg (hJ : ∀ e, 0 ≤ J e) (x y : V) (A : Set (E → Bool)) :
    0 ≤ G.openMass J x y A :=
  Finset.sum_nonneg fun _ _ => div_nonneg (unionWeight_nonneg hJ _ _) (sq_nonneg _)

theorem openMass_union_le (hJ : ∀ e, 0 ≤ J e) (x y : V) (A B : Set (E → Bool)) :
    G.openMass J x y (A ∪ B) ≤ G.openMass J x y A + G.openMass J x y B := by
  simp only [openMass, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  have hn : 0 ≤ unionWeight G.term J (spot (some x) + spot (some y)) o / (closed G.term J)^2 :=
    div_nonneg (unionWeight_nonneg hJ _ _) (sq_nonneg _)
  by_cases ha : o ∈ A <;> by_cases hb : o ∈ B <;> simp [ha, hb, hn]

theorem openMass_biUnion_le {ι : Type*} (hJ : ∀ e, 0 ≤ J e) (x y : V) (I : Finset ι)
    (A : ι → Set (E → Bool)) :
    G.openMass J x y (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, G.openMass J x y (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [openMass]
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (openMass_union_le hJ x y _ _).trans (add_le_add le_rfl ih)

theorem openMass_tone (G : Wiring V E) (J : E → ℝ) (x y : V) (S : Set (E → Bool)) :
    G.openMass J x y S =
      (∑ o with o ∈ S, ∑ η, tone G.term J o (spot (some x) + spot (some y)) η) /
        (numerator Finset.univ G.term J 0)^2 := by
  rw [openMass, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [tone_sum, closed, div_pow, div_div_eq_mul_div, mul_pow, mul_comm (cosine J ^ 2)]

theorem openMass_univ (G : Wiring V E) (J : E → ℝ) (x y : V) :
    G.openMass J x y Set.univ =
      G.mean J (fun η => signAt η (some x) * signAt η (some y)) := by
  have h := tone_test G.term J (spot (some x) + spot (some y)) (fun _ => 1)
  simp only [one_mul] at h
  rw [openMass_tone]
  simp only [Set.mem_univ, Finset.filter_true, h, ← Finset.mul_sum]
  have hz : (∑ τ, boltzmann Finset.univ G.term J τ) = numerator Finset.univ G.term J 0 := by
    simp only [numerator, monomial_zero, mul_one]
  rw [hz, ← Finset.sum_mul, sq, mul_div_mul_right _ _ (partition_pos _ _ _).ne', mean,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun η _ => by
    rw [monomial_add, monomial_spot, monomial_spot, chance, mul_div_assoc]

theorem openMass_joined (G : Wiring V E) (J : E → ℝ) (x y : V) :
    G.openMass J x y {o | some x ∈ G.component o} =
      G.mean J (fun η => signAt η (some x)) * G.mean J (fun η => signAt η (some y)) := by
  have hm := tone_test G.term J (spot (some x) + spot (some y)) (fun η => signAt η (some x))
  simp_rw [tone_mean] at hm
  rw [openMass_tone, Finset.sum_filter]
  simp only [Set.mem_ofPred_eq]
  rw [hm, mul_comm (G.mean J _), mean, mean, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hs : signAt σ (some x) * signAt σ (some x) = 1 := by
    rw [← abs_mul_abs_self, abs_signAt, one_mul]
  have hr : signAt σ (some x) * signAt τ (some x) * (signAt σ (some x) * signAt σ (some y)) =
      signAt σ (some y) * signAt τ (some x) := by
    linear_combination signAt τ (some x) * signAt σ (some y) * hs
  rw [signAt_multiply, monomial_add, monomial_spot, monomial_spot, chance, chance, sq, hr]
  field_simp

/-- The covariance of two signs, continuity/scalar-variance/finite.md (4). -/
theorem openMass_apart (G : Wiring V E) (J : E → ℝ) (x y : V) :
    G.openMass J x y {o | some x ∉ G.component o} =
      G.mean J (fun η => signAt η (some x) * signAt η (some y)) -
        G.mean J (fun η => signAt η (some x)) * G.mean J (fun η => signAt η (some y)) := by
  rw [← openMass_univ, ← openMass_joined, openMass, openMass, openMass]
  simp only [Set.mem_univ, Finset.filter_true, Set.mem_ofPred_eq]
  exact (sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm).symm

/-- The component of the exterior rarely avoids a set with a positive overlap,
continuity/scalar-variance/finite.md (5). -/
theorem openMass_avoid (hJ : ∀ e, 0 ≤ J e) (x y : V) (U : Finset V) (w : V → ℝ) :
    G.openMass J x y {o | ∀ z ∈ U, some z ∉ G.component o} ≤ 2 * G.mismatch J U w := by
  let p := spot (some x) + spot (some y)
  let F (η : V → Bool) : ℝ := if (∑ z ∈ U, w z * signAt η (some z)) ≤ 0 then 1 else 0
  have hf (η : V → Bool) : 0 ≤ F η := ite_nonneg zero_le_one le_rfl
  have hz := partition_pos Finset.univ G.term J
  have hm : 2 * G.mismatch J U w = (2 * ∑ σ, ∑ τ, F (multiplySpins σ τ) *
      boltzmann Finset.univ G.term J σ * boltzmann Finset.univ G.term J τ) /
        (numerator Finset.univ G.term J 0)^2 := by
    rw [mul_div_assoc, mismatch, Finset.sum_div]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [F, signAt_multiply, chance]
    field_simp
  rw [openMass_tone, hm]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ 2 * ∑ o, ∑ η, F η * tone G.term J o p η := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun o _ => ?_
      split
      · next ho =>
        simpa only [Finset.sum_filter, F, ite_mul, one_mul, zero_mul] using
          tone_avoid hJ o p U w ho
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun η _ =>
          mul_nonneg (hf η) (tone_nonneg hJ o p η))
    _ ≤ _ := by
      rw [tone_test]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
        Finset.sum_le_sum fun τ _ => ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.exp_pos _).le) (Real.exp_pos _).le
      exact mul_le_of_le_one_right (hf (multiplySpins σ τ))
        ((le_abs_self _).trans_eq (monomial_abs p σ))

/-- A bound for the independent open edges at every pair of edge sets with
the given sources bounds the mass. -/
theorem openMass_le (hJ : ∀ e, 0 ≤ J e) (S : Set (E → Bool)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ D, Allowed G.term (spot (some x) + spot (some y)) D → ∀ F,
      prob (extra J) {ω | union D F ω ∈ S} ≤ q) : G.openMass J x y S ≤ q := by
  let p := spot (some x) + spot (some y)
  have hs (S : Set (E → Bool)) : G.openMass J x y S =
      (∑ D with Allowed G.term p D, ∑ F with Allowed G.term 0 F,
        mass J D * mass J F * prob (extra J) {ω | union D F ω ∈ S}) / (closed G.term J)^2 := by
    rw [openMass, ← Finset.sum_div]
    refine congrArg (· / _) ?_
    unfold unionWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_comm, prob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_ite_eq]
    by_cases h : union D F ω ∈ S <;> simp [Set.indicator, h]
  have hu : G.openMass J x y Set.univ ≤ 1 := by
    rw [openMass_univ, mean, ← G.sum_chance J]
    refine Finset.sum_le_sum fun η _ => mul_le_of_le_one_left (G.chance_pos J η).le ?_
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_signAt, abs_signAt, one_mul]
  refine le_trans ?_ (mul_le_of_le_one_left hq hu)
  rw [hs, hs, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun D hD => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun F _ => ?_
  simp only [Set.mem_univ, Set.ofPred_true, prob_univ, mul_one]
  exact mul_le_mul_of_nonneg_left (h D (Finset.mem_filter.mp hD).2 F)
    (mul_nonneg (mass_nonneg hJ D) (mass_nonneg hJ F))

end Wiring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
