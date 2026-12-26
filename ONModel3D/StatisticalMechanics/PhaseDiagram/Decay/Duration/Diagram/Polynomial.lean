module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Degree

/-! The polynomial of the optional labels, and the leading coefficient as a polynomial
of the auxiliary source, nullcone/diagram.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

open Polynomial

section
variable {ι : Type}

/-- One optional label at every marked vertex. -/
def optional (s : Finset ι) (U : Finset ι → ℝ) : ℝ[X] :=
  ∑ D ∈ s.powerset, C ((-1) ^ D.card * U D) * X ^ D.card

theorem optional_coeff (s : Finset ι) (U : Finset ι → ℝ) (l : ℕ) :
    (optional s U).coeff l = (-1) ^ l * ∑ D ∈ s.powersetCard l, U D := by
  simp only [optional, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [← sum_filter, mul_sum]
  refine sum_congr (by ext; simp [mem_powersetCard, eq_comm]) fun D hD => ?_
  have hd := (mem_powersetCard.mp hD).2
  rw [hd]

theorem optional_initial (s : Finset ι) (U : Finset ι → ℝ) : Initial (optional s U) s U := by
  constructor
  · rw [optional_coeff, powersetCard_zero, sum_singleton, pow_zero, one_mul]
  · rw [optional_coeff, powersetCard_one, sum_map, pow_one, neg_one_mul]
    rfl
  · rw [optional_coeff]
    norm_num

theorem optional_top (s : Finset ι) (U : Finset ι → ℝ) :
    (optional s U).coeff s.card = (-1) ^ s.card * U s := by
  rw [optional_coeff, powersetCard_self, sum_singleton]

theorem optional_degree (s : Finset ι) (U : Finset ι → ℝ) : (optional s U).natDegree ≤ s.card :=
  natDegree_sum_le_of_forall_le _ _ fun _ hD => (natDegree_C_mul_X_pow_le _ _).trans
    (card_le_card (mem_powerset.mp hD))

end

/-- The top coefficient, as a polynomial of the auxiliary parameter `z`. -/
def source (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (d : ℕ) : ℝ[X] :=
  ∑ T ∈ A.powerset, C ((-1) ^ s.card * ((-1 / (d : ℝ)) ^ T.card *
    phase (s.card + s.card + T.card)) * word i j ν R f x (s ∪ T) s) * X ^ T.card

theorem source_eval (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (d : ℕ) (z : ℝ) :
    (source i j ν R f x A s d).eval z =
      (optional s (term i j ν R f x A s (z / d))).coeff s.card := by
  rw [optional_top, term, transform, mul_sum]
  simp only [source, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun T _ => ?_
  rw [show -(z / d) = (-1 / d) * z by ring, mul_pow]
  ring

theorem source_zero (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (d : ℕ) :
    (source i j ν R f x A s d).eval 0 = word i j ν R f x s s := by
  rw [source_eval, optional_top, term, transform, sum_eq_single_of_mem ∅
    (mem_powerset.mpr (empty_subset _))]
  · have he : phase (s.card + s.card) = (-1) ^ s.card := by
      rw [phase, ← two_mul, pow_mul, Complex.I_sq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp only [card_empty, pow_zero, Nat.add_zero, he, one_mul, union_empty]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · intro T _ hT
    have h1 : T.card ≠ 0 := fun h => hT (card_eq_zero.mp h)
    rw [zero_div, neg_zero, zero_pow h1, zero_mul, zero_mul]

theorem source_degree (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hA : ∀ a ∈ A, ∀ b ∈ A, skew i (f a) (f b) = 0)
    (x : Fin n → Site) (R d : ℕ) (s : Finset (Fin n)) :
    (source i j ν R f x A s d).natDegree ≤ 2 * s.card := by
  refine natDegree_sum_le_of_forall_le _ _ fun T hT => ?_
  by_cases hc : T.card ≤ 2 * s.card
  · exact (natDegree_C_mul_X_pow_le _ _).trans hc
  · have hsub := mem_powerset.mp hT
    have hz := word_too_many (s := s) (D := s) (A := T) (f := f) h hij
      (fun _ ha _ hb => hA _ (hsub ha) _ (hsub hb)) (by omega) x R
    simp [hz]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
