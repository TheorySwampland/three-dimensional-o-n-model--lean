module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Selection
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp

/-! Exact averaging over the public plan. A choice is made in every
block before thinning. The unused choices are therefore still available
when the magnetic readings are completed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset Stress.Fixed.Gap.Screen.Blocks MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Selection

variable {I : Type} [Fintype I] [DecidableEq I] {N : I → Finset I} {K : ℕ}
    {A V : I → Finset Site}

/-- Every independent block draw, including those rejected by thinning. -/
abbrev Draw (A : I → Finset Site) := (i : I) → ↥(A i)

abbrev Sample (N : I → Finset I) (A : I → Finset Site) :=
  ↥(family univ N) × Draw A

theorem sample_nonempty (N : I → Finset I) (ha : ∀ i, (A i).Nonempty) :
    Nonempty (Sample N A) :=
  ⟨⟨∅, empty_mem _ _⟩, fun i => ⟨_,(ha i).choose_spec⟩⟩

def chance (A V : I → Finset Site) (i : I) := ((V i).card : ℝ) / (A i).card

omit [Fintype I] in
private theorem one_draw (ha : ∀ i, (A i).Nonempty) (hv : ∀ i, V i ⊆ A i)
    (S : Finset I) (i : I) :
    (∑ u : ↥(A i), if i ∈ S ∧ u.val ∈ V i then (0:ℝ) else 1) =
      (if i ∈ S then 1 - chance A V i else 1) * (A i).card := by
  by_cases hi : i ∈ S
  · simp only [hi,true_and,ite_true,chance]
    have hp : 0 < ((A i).card : ℝ) := Nat.cast_pos.mpr (ha i).card_pos
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne',
      sum_coe_sort (A i) (fun u => if u ∈ V i then (0:ℝ) else 1)]
    have he : (A i).filter (fun u => u ∉ V i) = A i \ V i := by
      ext u
      simp
    have hs (u : Site) : (if u ∈ V i then (0:ℝ) else 1) = if u ∉ V i then 1 else 0 := by
      simp only [ite_not]
    simp_rw [hs]
    rw [← sum_filter,he,sum_const,card_sdiff_of_subset (hv i),nsmul_eq_mul,
      Nat.cast_sub (card_le_card (hv i)),mul_one]
  simp [hi]

private def safe (V : I → Finset Site) (ω : Sample N A) :=
  ∏ i : I, if i ∈ ω.1.val ∧ (ω.2 i).val ∈ V i then (0:ℝ) else 1

private theorem sum_safe (ha : ∀ i, (A i).Nonempty) (hv : ∀ i, V i ⊆ A i)
    (N : I → Finset I) :
    (∑ ω : Sample N A, safe V ω) =
      (∑ S ∈ family univ N, score (chance A V) univ S) * Fintype.card (Draw A) := by
  rw [Fintype.sum_prod_type, sum_mul, ← sum_coe_sort (family univ N)]
  refine sum_congr rfl fun S _ => ?_
  unfold safe
  rw [← Fintype.prod_sum (κ := fun i => ↥(A i))
    (fun i u => if i ∈ S.val ∧ u.val ∈ V i then (0:ℝ) else 1)]
  simp_rw [one_draw ha hv,prod_mul_distrib]
  simp only [score, Draw, Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]

/-- Any event forcing a miss in every retained block is exponentially rare. -/
theorem probability [MeasurableSpace (Sample N A)] [MeasurableSingletonClass (Sample N A)]
    (hn : ∀ i, i ∈ N i) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hk : ∀ i, (N i).card ≤ K) (ha : ∀ i, (A i).Nonempty) (hv : ∀ i, V i ⊆ A i)
    (B : Set (Sample N A)) (hb : ∀ ω ∈ B, ∀ i ∈ ω.1.val, (ω.2 i).val ∉ V i) :
    uniformOn Set.univ B ≤ ENNReal.ofReal
      (Real.exp (-((∑ i, chance A V i) / (2:ℝ)^K))) := by
  classical
  have := sample_nonempty N ha
  have hp (i) : chance A V i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold chance; positivity, ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (hv i)) (Nat.cast_nonneg _)
  let T := univ.filter (fun ω => ω ∈ B)
  have he : B = (T : Set (Sample N A)) := by ext; simp [T]
  have ht : (T.card : ℝ) ≤ ∑ ω : Sample N A, safe V ω := by
    refine le_trans (b := ∑ ω ∈ T, safe V ω) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => prod_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one)
    have hz (ω : Sample N A) (hω : ω ∈ T) : safe V ω = 1 :=
      prod_eq_one fun i _ => ite_eq_right fun h => hb ω (mem_filter.mp hω).2 i h.1 h.2
    rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_safe ha hv] at ht
  rw [uniformOn_univ,he, Measure.count_apply_finset,
    ← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top T.card)
      (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Sample N A) : ℝ≥0∞) ≠ 0)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card (Sample N A) : ℝ))]
  refine ht.trans ?_
  unfold Sample
  rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (miss hn hs hk hp (Subset.refl _)) (Nat.cast_nonneg _)

end Selection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
