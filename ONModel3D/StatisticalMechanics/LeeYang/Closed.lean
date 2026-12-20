module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! Closure of real-rootedness under pointwise limits with a uniform
degree bound, continuity/cone-heat.md, lines 28–47. The leading coefficient
may vanish in the limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

variable {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {p : ℝ[X]} {d : ℕ}

theorem splits_iff_map_roots (hp : p ≠ 0) :
    p.Splits ↔ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
  constructor
  · intro hs z hz
    obtain ⟨r, rfl⟩ := hs.mem_range_of_isRoot hp hz
    exact Complex.ofReal_im r
  · intro h
    refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_
    exact ⟨z.re, Complex.ext rfl (h z (isRoot_of_mem_roots hz)).symm⟩

theorem splits_iff_complex_roots (hp : p ≠ 0) :
    p.Splits ↔ ∀ z : ℂ, aeval z p = 0 → z.im = 0 := by
  simp only [splits_iff_map_roots hp, IsRoot.def, eval_map_algebraMap]

/-- Interpolation on a single finite set of real nodes suffices for
both the approximants and the proposed limit. -/
theorem tendsto_aeval_of_natDegree_le (hd : ∀ᶠ a in l, (P a).natDegree ≤ d)
    (ht : ∀ t : ℝ, Tendsto (fun a => (P a).eval t) l (𝓝 (p.eval t))) (z : ℂ) :
    Tendsto (fun a => aeval z (P a)) l (𝓝 (aeval z p)) := by
  let s := Finset.range (d + p.natDegree + 1)
  let v : ℕ → ℝ := fun n => n
  have hv : Set.InjOn v (s : Set ℕ) := Nat.cast_injective.injOn
  have he (q : ℝ[X]) (hq : q.natDegree ≤ d + p.natDegree) :
      aeval z q = ∑ i ∈ s, algebraMap ℝ ℂ (q.eval (v i)) * aeval z (Lagrange.basis s v i) := by
    have hlt : q.natDegree < s.card := by simp [s, hq]
    have hg : q.degree < s.card := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    conv_lhs => rw [Lagrange.eq_interpolate hv hg, Lagrange.interpolate_apply]
    simp only [map_sum, map_mul, aeval_C]
  rw [he p (Nat.le_add_left _ _)]
  have hs := tendsto_finsetSum s fun i _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (ht (v i))).mul_const
      (aeval z (Lagrange.basis s v i))
  refine hs.congr' ?_
  filter_upwards [hd] with a ha
  exact (he (P a) (ha.trans (Nat.le_add_right _ _))).symm

private theorem root_bound (y : ℝ) {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) :
    ‖y - r‖ ≤ (1 + ‖(y : ℂ) - z‖ / |z.im|) * ‖z - r‖ := by
  have hle : |z.im| ≤ ‖z - r‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - r)
  have h := mul_le_mul_of_nonneg_left hle
    (div_nonneg (norm_nonneg ((y : ℂ) - z)) (abs_nonneg z.im))
  rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hz)] at h
  rw [← Complex.norm_real, Complex.ofReal_sub, add_mul, one_mul, add_comm]
  have ht := norm_add_le ((y : ℂ) - z) (z - r)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add_left h _)

private theorem product_bound (y : ℝ) (z : ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r : ℝ, ‖y - r‖ ≤ C * ‖z - r‖) (s : Multiset ℝ) :
    ‖(s.map (y - ·)).prod‖ ≤ C ^ s.card * ‖(s.map fun r : ℝ => z - r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    refine (mul_le_mul (h r) ih (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).trans_eq ?_
    ac_rfl

theorem norm_eval_le_of_splits (hs : p.Splits) (hd : p.natDegree ≤ d)
    (y : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖p.eval y‖ ≤ (1 + ‖(y : ℂ) - z‖ / |z.im|) ^ d * ‖aeval z p‖ := by
  have hc : 1 ≤ 1 + ‖(y : ℂ) - z‖ / |z.im| :=
    le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (abs_nonneg _))
  have hm := product_bound y z (zero_le_one.trans hc) (root_bound y hz) p.roots
  rw [← hs.natDegree_eq_card_roots] at hm
  rw [hs.eval_eq_prod_roots, ← eval_map_algebraMap, (hs.map (algebraMap ℝ ℂ)).eval_eq_prod_roots,
    hs.roots_map, Multiset.map_map, leadingCoeff_map, norm_mul, norm_mul]
  rw [show ‖algebraMap ℝ ℂ p.leadingCoeff‖ = ‖p.leadingCoeff‖ from Complex.norm_real _,
    mul_left_comm (_ ^ d)]
  exact mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hd) (norm_nonneg _))) (norm_nonneg _)

theorem splits_of_tendsto [NeBot l] (hd : ∀ᶠ a in l, (P a).natDegree ≤ d)
    (hs : ∀ᶠ a in l, (P a).Splits)
    (ht : ∀ t : ℝ, Tendsto (fun a => (P a).eval t) l (𝓝 (p.eval t))) : p.Splits := by
  by_cases hp : p = 0
  · exact hp ▸ Splits.zero
  refine (splits_iff_complex_roots hp).mpr fun z hz => ?_
  by_contra hn
  apply hp
  apply Polynomial.funext
  intro y
  have he := (tendsto_aeval_of_natDegree_le hd ht z).norm.const_mul
    ((1 + ‖(y : ℂ) - z‖ / |z.im|) ^ d)
  have h := le_of_tendsto_of_tendsto (ht y).norm he
    ((hs.and hd).mono fun _ ha => norm_eval_le_of_splits ha.1 ha.2 y hn)
  rw [hz, norm_zero, mul_zero] at h
  exact (norm_le_zero_iff.mp h).trans (eval_zero).symm

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
