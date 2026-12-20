module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-! Openness of simple real splitting at fixed degree,
continuity/cone-heat.md, lines 28–38. Use a sign change in each of
finitely many disjoint neighborhoods of the roots. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {p : ℝ[X]}

private theorem sign_change (hn : p.roots.Nodup) {x : ℝ} (hx : x ∈ p.roots)
    {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ U ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨hp,hr⟩ := mem_roots'.mp hx
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
  subst p
  rw [roots_mul hp, roots_X_sub_C, Multiset.singleton_add, Multiset.nodup_cons] at hn
  have hne : q.eval x ≠ 0 := fun h =>
    hn.1 (mem_roots'.mpr ⟨right_ne_zero_of_mul hp, h⟩)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < q.eval y * q.eval x :=
    (q.continuousAt.mul_const (q.eval x)).eventually
      (lt_mem_nhds (mul_self_pos.mpr hne))
  obtain ⟨u, v, ⟨hux, hxv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hpos)
  obtain ⟨a, hua, hax⟩ := exists_between hux
  obtain ⟨b, hxb, hbv⟩ := exists_between hxv
  have hab := hax.trans hxb
  have hsub : Icc a b ⊆ Ioo u v :=
    fun _ h => ⟨hua.trans_le h.1, h.2.trans_lt hbv⟩
  refine ⟨a,b,hab,fun y hy => (huv (hsub hy)).1,?_⟩
  have ha : 0 < q.eval a * q.eval x := (huv (hsub (left_mem_Icc.mpr hab.le))).2
  have hb : 0 < q.eval b * q.eval x := (huv (hsub (right_mem_Icc.mpr hab.le))).2
  have hprod := mul_pos ha hb
  rw [mul_mul_mul_comm] at hprod
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hax) (sub_pos.mpr hxb))
    (pos_of_mul_pos_left hprod (mul_self_nonneg _))

theorem eventually_root (hn : p.roots.Nodup)
    (ht : ∀ t : ℝ, Tendsto (fun a => (P a).eval t) l (𝓝 (p.eval t)))
    {x : ℝ} (hx : x ∈ p.roots) {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∀ᶠ a in l, ∃ y ∈ (P a).roots, y ∈ U := by
  obtain ⟨u,v,huv,hs,hsgn⟩ := sign_change hn hx hu
  filter_upwards [((ht u).mul (ht v)).eventually_lt_const hsgn] with a ha
  have hne : P a ≠ 0 := by
    intro he
    simp [he] at ha
  have hzero : 0 ∈ (fun t => (P a).eval t) '' Icc u v := by
    rcases mul_neg_iff.mp ha with h | h
    · exact intermediate_value_Icc' huv.le (P a).continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc huv.le (P a).continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨y,hy,he⟩ := hzero
  exact ⟨y, (mem_roots hne).mpr he, hs hy⟩

theorem eventually_simple {d : ℕ} (hp : p.natDegree = d) (hs : p.Splits) (hn : p.roots.Nodup)
    (hd : ∀ᶠ a in l, (P a).natDegree ≤ d)
    (ht : ∀ t : ℝ, Tendsto (fun a => (P a).eval t) l (𝓝 (p.eval t))) :
    ∀ᶠ a in l, (P a).natDegree = d ∧ (P a).Splits ∧ (P a).roots.Nodup := by
  let S := p.roots.toFinset
  obtain ⟨U, hu, hsep⟩ := S.finite_toSet.t2_separation
  have he : ∀ᶠ a in l, ∀ x : ↥S, ∃ y : ↥(P a).roots.toFinset, y.val ∈ U x.val := by
    refine eventually_all.mpr fun x => ?_
    have hx := Multiset.mem_toFinset.mp x.property
    filter_upwards [eventually_root hn ht hx ((hu x.val).2.mem_nhds (hu x.val).1)] with a ha
    obtain ⟨y,hy,hyu⟩ := ha
    exact ⟨⟨y,Multiset.mem_toFinset.mpr hy⟩,hyu⟩
  filter_upwards [he,hd] with a ha hdeg
  choose g hg using ha
  have hi : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hdxy := hsep x.property y.property (mt Subtype.ext hne)
    exact Set.disjoint_left.mp hdxy (hg x) (hxy.symm ▸ hg y)
  have hcard := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_coe, S, Multiset.toFinset_card_of_nodup hn,
    ← hs.natDegree_eq_card_roots, hp] at hcard
  have h₁ := (P a).roots.toFinset_card_le
  have h₂ := card_roots' (P a)
  rw [splits_iff_card_roots, ← Multiset.toFinset_card_eq_card_iff_nodup]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
