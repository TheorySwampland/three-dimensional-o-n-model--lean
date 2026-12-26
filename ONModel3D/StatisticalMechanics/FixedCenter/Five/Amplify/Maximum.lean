module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Price

/-! The penalized maximum over subsets costs at most t per site. This is
the fixed-data form of centerstep/transfer.md (2), with no independence
assumption on the exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open Split (Box base plus mass law base_weight)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D p C t : ℝ} {d : V → ℝ}

theorem subset_cost (V : Type) [Fintype V] {t : ℝ} (ht : 0 < t) :
    (∑ B : Finset V, t ^ B.card) ≤ Real.exp (t * Fintype.card V) := by
  classical
  have he : (∑ B : Finset V, t ^ B.card) = (t + 1) ^ Fintype.card V := by
    have hu : (univ : Finset V).powerset = univ := by ext B; simp
    simpa only [prod_const, card_univ, hu] using
      (prod_add_one (f := fun _ : V => t) univ).symm
  rw [he, mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

theorem fixed_discount (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (ht : 0 < t) (B : Finset V) :
    (∫ w, Real.exp (-((penalty D p C - Real.log t) * B.card)) * Real.exp (A u v J s d B w)
      ∂law d (base u v J d)) ≤ t ^ B.card *
        Real.exp (Real.log (mass d (plus u v J (fun e => p * s e) d) / mass d (base u v J d)) / p) := by
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (fixed_bound h hd hp hC hst s B)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_log ht, ← Real.exp_natCast_mul, ← Real.exp_add,
    Real.log_exp]
  congr 1
  ring

theorem price_log_le (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (ht : 0 < t) :
    Real.log (∫ w, Real.exp (price u v J s d (penalty D p C - Real.log t) w)
      ∂law d (base u v J d)) ≤
      Real.log (mass d (plus u v J (fun e => p * s e) d) / mass d (base u v J d)) / p +
        t * Fintype.card V := by
  let L := penalty D p C - Real.log t
  let H (B : Finset V) (w : V → ℝ) := Real.exp (-(L * B.card)) * Real.exp (A u v J s d B w)
  let μ := law d (base u v J d)
  have hb := base_weight u v J d
  have : IsProbabilityMeasure μ := hb.prob hd
  have hi (B : Finset V) : Integrable (H B) μ :=
    (hb.integrable hd (continuous_A h s d B).rexp.continuousOn).const_mul _
  have hj : Integrable (fun w => Real.exp (price u v J s d L w)) μ :=
    hb.integrable hd (continuous_price h s d L).rexp.continuousOn
  refine (Real.log_le_iff_le_exp (integral_exp_pos hj)).mpr ?_
  refine (integral_mono hj (integrable_finsetSum univ fun B _ => hi B)
    (exp_price_le u v J s d L)).trans ?_
  rw [integral_finsetSum univ fun B _ => hi B]
  refine (sum_le_sum fun B _ => fixed_discount h hd hp hC hst s ht B).trans ?_
  rw [← sum_mul, Real.exp_add, mul_comm (Real.exp (_ / p))]
  exact mul_le_mul_of_nonneg_right (subset_cost V ht) (Real.exp_pos _).le

/-- One penalty works for every finite network of the given degree, every
positive box, and every shift. -/
theorem price_bound (D : ℝ) {p : ℝ} (hp : 1 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ} {d : V → ℝ},
      Network u v J D → Box d → ∀ (s : E → ℝ) (t : ℝ), 0 < t →
        Real.log (∫ w, Real.exp (price u v J s d (C - Real.log t) w) ∂law d (base u v J d)) ≤
          Real.log (mass d (plus u v J (fun e => p * s e) d) / mass d (base u v J d)) / p +
            t * Fintype.card V := by
  obtain ⟨C, hC, hc⟩ := stable D hp (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  exact ⟨penalty D p C, penalty_pos D hp hC, fun {_ _ _ _ _ _ _ _ _} h hd s _ ht =>
    price_log_le h hd hp hC (hc h) s ht⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
