module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! Positive roots in continuity/cone-source.md, equation (4).
The sign test adapts PhaseDiagram.Length.Roots to the open positive half-line.
The weight is strictly positive there and need not be continuous. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory Polynomial Set

private theorem exists_sign_test (S : Finset ℝ) {P : Polynomial ℝ} (hne : P ≠ 0)
    (hall : ∀ x ∈ Ioi (0 : ℝ), P.eval x = 0 → x ∈ S) :
    ∃ Q : Polynomial ℝ, Q ≠ 0 ∧ Q.natDegree ≤ S.card ∧
      ∀ x ∈ Ioi (0 : ℝ), 0 ≤ P.eval x * Q.eval x := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    by_cases hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ P.eval x
    · exact ⟨1,one_ne_zero,by simp,fun x hx => by simpa using hn x hx⟩
    push Not at hn
    obtain ⟨x,hx,hneg⟩ := hn
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp,fun y hy => ?_⟩
    simp only [eval_neg,eval_one,mul_neg,mul_one,neg_nonneg]
    by_contra! hp
    obtain ⟨z,hz,he⟩ := isPreconnected_Ioi.intermediate_value hx hy P.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval x) (P.eval y) from ⟨hneg.le,hp.le⟩)
    exact Finset.notMem_empty z (hall z hz he)
  | @insert a S ha ih =>
    obtain ⟨R,he,hr⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne a
    have hr0 : R ≠ 0 := fun hz => hr (hz.symm ▸ dvd_zero _)
    have hall' (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) (hz : R.eval x = 0) : x ∈ S := by
      have hp : P.eval x = 0 := by rw [he,eval_mul,hz,mul_zero]
      refine (Finset.mem_insert.mp (hall x hx hp)).resolve_left ?_
      rintro rfl
      exact hr (dvd_iff_isRoot.mpr hz)
    obtain ⟨Q,hq,hdeg,hpos⟩ := ih hr0 hall'
    rw [Finset.card_insert_of_notMem ha]
    by_cases hm : Even (P.rootMultiplicity a)
    · refine ⟨Q,hq,hdeg.trans (Nat.le_succ _),fun x hx => ?_⟩
      rw [he,eval_mul,eval_pow,mul_assoc]
      exact mul_nonneg (hm.pow_nonneg _) (hpos x hx)
    · have hlin := X_sub_C_ne_zero a
      refine ⟨Q * (X - C a),mul_ne_zero hq hlin,?_,fun x hx => ?_⟩
      · rw [natDegree_mul hq hlin,natDegree_X_sub_C]
        exact Nat.add_le_add_right hdeg 1
      rw [he,eval_mul,eval_pow,eval_mul]
      refine le_of_le_of_eq (mul_nonneg ((Nat.even_add_one.mpr hm).pow_nonneg
        ((X - C a).eval x)) (hpos x hx)) ?_
      rw [pow_succ]
      ring

variable {w : ℝ → ℝ} {P : ℝ[X]}

theorem positive_simple_roots_of_orthogonal
    (hw : ∀ x : ℝ, 0 < x → 0 < w x) (hp : P ≠ 0)
    (hi : ∀ Q : ℝ[X], Q.natDegree < P.natDegree →
      IntegrableOn (fun x => w x * P.eval x * Q.eval x) (Ioi 0))
    (ho : ∀ Q : ℝ[X], Q.natDegree < P.natDegree →
      (∫ x in Ioi (0 : ℝ), w x * P.eval x * Q.eval x) = 0) :
    P.Splits ∧ P.roots.Nodup ∧ ∀ x ∈ P.roots, 0 < x := by
  let S := P.roots.toFinset.filter (0 < ·)
  have hall (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) (hz : P.eval x = 0) : x ∈ S :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz), hx⟩
  obtain ⟨Q,hq,hdeg,hpos⟩ := exists_sign_test S hp hall
  have hle : P.natDegree ≤ S.card := by
    by_contra! hlt
    have hd := hdeg.trans_lt hlt
    have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x => w x * P.eval x * Q.eval x) := by
      filter_upwards [ha] with x hx
      rw [Pi.zero_apply, mul_assoc]
      exact mul_nonneg (hw x hx).le (hpos x hx)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hi Q hd)).mp (ho Q hd)
    have ht := (P * Q).roots.toFinset.finite_toSet.countable.ae_notMem
      (volume.restrict (Ioi (0 : ℝ)))
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    obtain ⟨x, hx, hx', hx''⟩ := (ha.and (hz.and ht)).exists
    apply hx''
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (mul_ne_zero hp hq), IsRoot, eval_mul]
    exact (mul_eq_zero.mp ((mul_assoc _ _ _).symm.trans hx')).resolve_left (hw x hx).ne'
  have hsub : S ⊆ P.roots.toFinset := Finset.filter_subset _ _
  have hcard := P.roots.toFinset_card_le.trans (card_roots' P)
  have he := Finset.eq_of_subset_of_card_le hsub (hcard.trans hle)
  have heq := hcard.antisymm (hle.trans (Finset.card_le_card hsub))
  have hc := (card_roots' P).antisymm (heq.symm.trans_le P.roots.toFinset_card_le)
  refine ⟨splits_iff_card_roots.mpr hc, Multiset.toFinset_card_eq_card_iff_nodup.mp
    (heq.trans hc.symm), fun x hx => ?_⟩
  have hx' : x ∈ S := he.symm ▸ Multiset.mem_toFinset.mpr hx
  exact (Finset.mem_filter.mp hx').2

theorem positive_roots_of_orthogonal
    (hw : ∀ x : ℝ, 0 < x → 0 < w x) (hp : P ≠ 0)
    (hi : ∀ Q : ℝ[X], Q.natDegree < P.natDegree →
      IntegrableOn (fun x => w x * P.eval x * Q.eval x) (Ioi 0))
    (ho : ∀ Q : ℝ[X], Q.natDegree < P.natDegree →
      (∫ x in Ioi (0 : ℝ), w x * P.eval x * Q.eval x) = 0) :
    P.Splits ∧ ∀ x ∈ P.roots, 0 < x := by
  obtain ⟨hs, _, hpos⟩ := positive_simple_roots_of_orthogonal hw hp hi ho
  exact ⟨hs, hpos⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
