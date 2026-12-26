module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Visit

/-! The exponential test for sites with more than K visits, as in
centerstep/slope.md (2). Sum over the possible sets of such sites and
charge a fixed cost for increasing all their radii by a constant factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

def mark (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

def boost (S : Finset V) (i : V) : ℝ := 3 * mark S i

omit [Fintype V] in
theorem mark_mem (S : Finset V) : mark S ∈ Set.Icc 0 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [mark, Pi.zero_apply, Pi.one_apply] <;>
    split <;> norm_num

theorem load_boost (u v : E → V) (S : Finset V) (m : Flow E) :
    load u v (boost S) m = ∑ i ∈ S, 3 * (count u v m i : ℝ) := by
  simp only [load, boost, mark, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_mem,
    univ_inter]

theorem Z_boost_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (S : Finset V) :
    Z u v J 0 (rescale w (boost S)) ≤ Real.exp (price D 3) ^ S.card * Z u v J 0 w := by
  have hs : (∑ i, mark S i * w i) ≤ S.card := by
    simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul S w 1 (fun i _ => hw.2 i)
  refine (ordinary_cost h hw (by norm_num : (0:ℝ) ≤ 3) (mark_mem S)).trans
    (mul_le_mul_of_nonneg_right ?_ (Z_pos h _ _).le)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm (S.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hs (price_nonneg _ _)

/-- Each flow is dominated by the summand for the set of its high-count sites. -/
theorem term_high_le (h : Network u v J D) (hw : 0 ≤ w) (K : ℝ) (m : Flow E) :
    term u v J 0 w m * Real.exp (2 * ∑ i, excess K (count u v m i)) ≤
      ∑ S ∈ (univ : Finset V).powerset,
        Real.exp (-K) ^ S.card * term u v J 0 (rescale w (boost S)) m := by
  let S := univ.filter (fun i => K < count u v m i)
  have hs : S ∈ (univ : Finset V).powerset := mem_powerset.mpr (subset_univ _)
  have hn (T : Finset V) (_ : T ∈ (univ : Finset V).powerset) :
      0 ≤ Real.exp (-K) ^ T.card * term u v J 0 (rescale w (boost T)) m :=
    mul_nonneg (by positivity) (term_nonneg h _ (rescale_nonneg hw _) _)
  refine le_trans ?_ (single_le_sum hn hs)
  rw [term_rescale, mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (term_nonneg h _ hw _)
  have he : ∑ i, excess K (count u v m i) = ∑ i ∈ S, (count u v m i : ℝ) := by
    rw [show S = univ.filter (fun i => K < count u v m i) from rfl, sum_filter]
    rfl
  rw [he, mul_sum, load_boost, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [(mem_filter.mp hi).2]

theorem Z_subset_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (K : ℝ) :
    (∑ S ∈ (univ : Finset V).powerset,
        Real.exp (-K) ^ S.card * Z u v J 0 (rescale w (boost S))) ≤
      Real.exp (Real.exp (price D 3) * Fintype.card V * Real.exp (-K)) * Z u v J 0 w := by
  let B := Real.exp (price D 3) * Real.exp (-K)
  have hg : (∑ S ∈ (univ : Finset V).powerset, B ^ S.card) = (B + 1) ^ Fintype.card V := by
    simpa only [prod_const, card_univ] using
      (prod_add_one (f := fun _ : V => B) univ).symm
  have hb : (B + 1) ^ Fintype.card V ≤
      Real.exp (Real.exp (price D 3) * Fintype.card V * Real.exp (-K)) := by
    have he : Real.exp (price D 3) * Fintype.card V * Real.exp (-K) = Fintype.card V * B := by
      unfold B
      ring
    rw [he, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by unfold B; positivity) (Real.add_one_le_exp _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg.le.trans hb) (Z_pos h _ _).le)
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  have ht := mul_le_mul_of_nonneg_left (Z_boost_le h hw S)
    (by positivity : 0 ≤ Real.exp (-K) ^ S.card)
  refine ht.trans_eq ?_
  rw [show B = Real.exp (price D 3) * Real.exp (-K) from rfl, mul_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
