module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Multiset.Fintype

/-! Root clusters of monic split polynomials, continuity/cone-heat.md, lines 45–47.
The coefficient bounds give a common compact box for every ordering of the roots.
The evaluation image of the closed set of bad orderings misses the limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology NNReal

variable {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {p : ℝ[X]} {d : ℕ}

private theorem enumerate_roots (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d) :
    ∃ r : Fin d → ℝ, p = ∏ i, (X - C (r i)) ∧ ∀ i, p.IsRoot (r i) := by
  classical
  have hc : Fintype.card p.roots = d := by
    rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, hd]
  let e : Fin d ≃ p.roots := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => ↑(e i), ?_, fun i => isRoot_of_mem_roots Multiset.coe_mem⟩
  refine (hs.eq_prod_roots_of_monic hp).trans ?_
  rw [← Multiset.map_univ p.roots (fun x => X - C x)]
  exact (e.prod_comp (fun x : p.roots => X - C (x : ℝ))).symm

private theorem eventually_bounded_roots
    (ha : ∀ᶠ a in l, (P a).Monic ∧ (P a).Splits ∧ (P a).natDegree = d)
    (ht : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (p.coeff i))) :
    ∃ B : ℝ, ∀ᶠ a in l, ∀ x, (P a).IsRoot x → |x| ≤ B := by
  let b := (Finset.range d).sup (fun i => ‖p.coeff i‖₊)
  have h : ∀ᶠ a in l, ∀ i ∈ Finset.range d, ‖(P a).coeff i‖₊ < b + 1 := by
    refine (eventually_all_finset _).mpr fun i hi => (ht i).nnNorm.eventually_lt_const ?_
    exact (Finset.le_sup (f := fun j => ‖p.coeff j‖₊) hi).trans_lt
      (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨((b + 1 + 1 : ℝ≥0) : ℝ), ?_⟩
  filter_upwards [ha, h] with a ha hb
  intro x hx
  have hbound : (P a).cauchyBound ≤ b + 1 + 1 := by
    rw [cauchyBound, ha.2.2, ha.1.leadingCoeff, nnNorm_one, div_one]
    exact add_le_add_left (Finset.sup_le fun i hi => (hb i hi).le) _
  rw [← Real.norm_eq_abs]
  exact NNReal.coe_le_coe.mpr ((hx.norm_lt_cauchyBound ha.1.ne_zero).le.trans hbound)

private theorem tendsto_eval_coefficients (hd : p.natDegree = d)
    (ha : ∀ᶠ a in l, (P a).natDegree = d)
    (ht : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (p.coeff i))) :
    Tendsto (fun a => fun x => (P a).eval x) l (𝓝 (fun x => p.eval x)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  rw [eval_eq_sum_range, hd]
  refine (tendsto_finsetSum _ fun i _ => (ht i).mul_const (x ^ i)).congr' ?_
  filter_upwards [ha] with a ha
  rw [eval_eq_sum_range, ha]

theorem eventually_roots_close (_hp : p.Monic) (_hs : p.Splits) (hd : p.natDegree = d)
    (ha : ∀ᶠ a in l, (P a).Monic ∧ (P a).Splits ∧ (P a).natDegree = d)
    (ht : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (p.coeff i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in l, ∃ r s : Fin d → ℝ, p = ∏ i, (X - C (r i)) ∧
      P a = ∏ i, (X - C (s i)) ∧ ∀ i, |r i - s i| < δ := by
  obtain ⟨B, hb⟩ := eventually_bounded_roots ha ht
  let K : Set (Fin d → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)
  let good : Set (Fin d → ℝ) :=
    {s | ∃ r : Fin d → ℝ, p = ∏ i, (X - C (r i)) ∧ ∀ i, |r i - s i| < δ}
  have ho : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨r, hr, h⟩
    have hi : ∀ᶠ t in 𝓝 s, ∀ i, |r i - t i| < δ :=
      eventually_all.mpr fun i =>
        ((continuous_const.sub (continuous_apply i)).abs.tendsto s).eventually_lt_const (h i)
    exact hi.mono fun _ h' => ⟨r, hr, h'⟩
  let f (s : Fin d → ℝ) (x : ℝ) := ∏ i, (x - s i)
  have hf : Continuous f := continuous_pi fun x =>
    continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)
  have hcf : IsClosed (f '' (K ∩ goodᶜ)) :=
    ((isCompact_Icc.inter_right ho.isClosed_compl).image hf).isClosed
  have hn : (fun x => p.eval x) ∉ f '' (K ∩ goodᶜ) := by
    rintro ⟨s, ⟨_, hs'⟩, he⟩
    refine hs' ⟨s, Polynomial.funext fun x => ?_, fun i => by simpa using hδ⟩
    simpa only [f, eval_prod, eval_sub, eval_X, eval_C] using (congrFun he x).symm
  have he := tendsto_eval_coefficients hd (ha.mono fun _ h => h.2.2) ht
  filter_upwards [ha, hb, he.eventually (hcf.isOpen_compl.eventually_mem hn)] with a ha hb hbad
  obtain ⟨s, hs', hroot⟩ := enumerate_roots ha.1 ha.2.1 ha.2.2
  have hK : s ∈ K :=
    ⟨fun i => (abs_le.mp (hb _ (hroot i))).1, fun i => (abs_le.mp (hb _ (hroot i))).2⟩
  have hg : s ∈ good := by
    by_contra h
    refine hbad ⟨s, ⟨hK, h⟩, ?_⟩
    funext x
    simp only [f, hs', eval_prod, eval_sub, eval_X, eval_C]
  obtain ⟨r, hr, h⟩ := hg
  exact ⟨r, s, hr, hs', h⟩

private theorem roots_of_factors (r : Fin d → ℝ) :
    (∏ i, (X - C (r i))).roots = Finset.univ.val.map r := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_map_val] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map r)

theorem eventually_roots_near_zero (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d)
    (ha : ∀ᶠ a in l, (P a).Monic ∧ (P a).Splits ∧ (P a).natDegree = d)
    (ht : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (p.coeff i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in l, p.rootMultiplicity 0 ≤ ((P a).roots.filter (fun x => |x| < δ)).card := by
  filter_upwards [eventually_roots_close hp hs hd ha ht hδ] with a h
  obtain ⟨r, s, hr, hs', hclose⟩ := h
  rw [← count_roots, Multiset.count_eq_card_filter_eq, hr, hs', roots_of_factors,
    roots_of_factors, Multiset.filter_map, Multiset.filter_map, Multiset.card_map,
    Multiset.card_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun i hi => ?_)
  change 0 = r i at hi
  simpa only [Function.comp_apply, ← hi, zero_sub, abs_neg] using hclose i

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
