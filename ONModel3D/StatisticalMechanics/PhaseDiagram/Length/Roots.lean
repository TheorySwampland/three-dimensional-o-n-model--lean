module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-! Zeros of an orthogonal polynomial in continuity/sphere.md, line 80.
Remove each interior root with its whole multiplicity and put one copy
of the linear factor into the test precisely when the multiplicity is odd. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Polynomial Set

/-- The test is a signed product of the factors at sign changes. The
finite set may contain extra points, whose multiplicities are zero. -/
private theorem exists_sign_test (S : Finset ℝ) {P : Polynomial ℝ} (hne : P ≠ 0)
    (hall : ∀ x ∈ Ioo (-1 : ℝ) 1, P.eval x = 0 → x ∈ S) :
    ∃ Q : Polynomial ℝ, Q ≠ 0 ∧ Q.natDegree ≤ S.card ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ P.eval x * Q.eval x := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    by_cases hn : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ P.eval x
    · exact ⟨1,one_ne_zero,by simp,fun x hx => by simpa using hn x hx⟩
    push Not at hn
    obtain ⟨x,hx,hneg⟩ := hn
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp,fun y hy => ?_⟩
    simp only [eval_neg,eval_one,mul_neg,mul_one,neg_nonneg]
    by_contra! hp
    obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hx hy P.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval x) (P.eval y) from ⟨hneg.le,hp.le⟩)
    exact Finset.notMem_empty z (hall z hz he)
  | @insert a S ha ih =>
    obtain ⟨R,he,hr⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne a
    have hr0 : R ≠ 0 := fun hz => hr (hz.symm ▸ dvd_zero _)
    have hall' (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) (hz : R.eval x = 0) : x ∈ S := by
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

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem integral_sign_test_pos
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    (hp : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {P Q : Polynomial ℝ} (hne : P ≠ 0) (hq : Q ≠ 0)
    (hn : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ P.eval x * Q.eval x) :
    0 < ∫ x, P.eval x * Q.eval x ∂μ := by
  let f (x : ℝ) := P.eval x * Q.eval x
  have hc : Continuous f := P.continuous.mul Q.continuous
  have hi : IntegrableOn f (Icc (-1 : ℝ) 1) μ := hc.integrableOn_Icc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hcl : closure (Ioo (-1 : ℝ) 1) ⊆ {x | 0 ≤ f x} :=
    closure_minimal (fun x hx => hn x hx) (isClosed_le continuous_const hc)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcl
  have hnn : 0 ≤ᵐ[μ] f := hs.mono fun _ hx => hcl hx
  apply (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr
  obtain ⟨x,hx,hout⟩ := (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finset
    (P * Q).roots.toFinset
  have hx' : x ∈ Function.support f := by
    intro hz
    apply hout
    rw [Multiset.mem_toFinset,mem_roots (mul_ne_zero hne hq),IsRoot,eval_mul]
    exact hz
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_Ioo.inter hc.isOpen_support).mem_nhds ⟨hx,hx'⟩)
  have hlt := hab.1.trans hab.2
  obtain ⟨ha,hb⟩ := (Ioo_subset_Ioo_iff hlt).mp (hsub.trans inter_subset_left)
  exact (hp a b ha hlt hb).trans_le (measure_mono (hsub.trans inter_subset_right))

theorem roots_of_orthogonal (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    (hp : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {P : Polynomial ℝ} (hne : P ≠ 0)
    (ho : ∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree →
      (∫ x, P.eval x * Q.eval x ∂μ) = 0) :
    P.roots.toFinset.card = P.natDegree ∧ ∀ x ∈ P.roots, x ∈ Ioo (-1 : ℝ) 1 := by
  let S := P.roots.toFinset.filter (· ∈ Ioo (-1 : ℝ) 1)
  have hall (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) (hz : P.eval x = 0) : x ∈ S :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hz),hx⟩
  obtain ⟨Q,hq,hdeg,hpos⟩ := exists_sign_test S hne hall
  have hle : P.natDegree ≤ S.card := by
    by_contra! hlt
    exact (integral_sign_test_pos hs hp hne hq hpos).ne' (ho Q (hdeg.trans_lt hlt))
  have hsub : S ⊆ P.roots.toFinset := Finset.filter_subset _ _
  have hcard := P.roots.toFinset_card_le.trans (card_roots' P)
  have he := Finset.eq_of_subset_of_card_le hsub (hcard.trans hle)
  refine ⟨hcard.antisymm (hle.trans (Finset.card_le_card hsub)),fun x hx => ?_⟩
  have hx' : x ∈ S := he.symm ▸ Multiset.mem_toFinset.mpr hx
  exact (Finset.mem_filter.mp hx').2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
