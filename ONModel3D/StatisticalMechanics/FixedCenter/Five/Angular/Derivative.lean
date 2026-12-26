module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Continuity

/-! The angular gradient on the closed orthant. The generating series
extends differentiably to a neighborhood before taking its logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

/-- The differential with a prescribed list of partial derivatives. -/
def linear (d : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i, d i • (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)

omit [DecidableEq V] in
theorem linear_apply (d x : V → ℝ) : linear d x = ∑ i, d i * x i := by
  simp [linear]

omit [DecidableEq V] in
theorem norm_linear_le (d : V → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖d i‖ ≤ M) :
    ‖linear d‖ ≤ Fintype.card V * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [linear_apply]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : V) : ‖d i * x i‖ ≤ M * ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (h i) (norm_le_pi_norm x i) (norm_nonneg _) hM)
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
    sum_le_sum (s := univ) (fun i _ => hi i)

theorem fderiv_term (u v : E → V) (J t : E → ℝ) (m : Flow E) (w : V → ℝ) :
    HasFDerivAt (fun x => term u v J t x m)
      (linear (fun i => diff u v J t w i m)) w := by
  have h := HasFDerivAt.finsetProd (u := univ)
    (g := fun i (x : V → ℝ) => x i ^ count u v m i)
    (fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i w).pow (count u v m i))
  refine (h.const_mul (atom u v J t m)).congr_fderiv ?_
  rw [smul_sum, linear]
  refine sum_congr rfl fun i _ => ?_
  simp only [diff, rest, nsmul_eq_mul, smul_smul, mul_assoc]

theorem hasSum_gradient (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) :
    HasSum (fun m => linear fun i => diff u v J t w i m)
      (Z u v J t w • linear (slope u v J t w)) := by
  simp only [linear, smul_sum, smul_smul]
  refine hasSum_sum (f := fun i m => diff u v J t w i m •
    (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)) fun i _ => ?_
  rw [mul_comm]
  exact (hasSum_diff h t w i).smul_const _

theorem fderiv_Z (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) :
    HasFDerivWithinAt (Z u v J t) (Z u v J t w • linear (slope u v J t w)) (Set.Ici 0) w := by
  let R := ‖w‖ + 1
  have hR : 0 ≤ R + 1 := by unfold R; positivity
  let f (m : Flow E) (x : V → ℝ) := term u v J t x m
  let df (m : Flow E) (x : V → ℝ) := linear fun i => diff u v J t x i m
  have hm := (hasSum_term u v J t (w := fun _ : V => R + 1) (fun _ => hR)).summable.mul_left
    (Fintype.card V : ℝ)
  have hx : w ∈ Metric.ball (0 : V → ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_add_of_pos_right _ zero_lt_one
  have hd : HasFDerivAt (fun x => ∑' m, term u v J t x m) (∑' m, df m w) w := by
    refine hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := df) hm Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun m x _ => fderiv_term _ _ _ _ _ _)
      (fun m x hxr => ?_) hx (hasSum_term u v J t hw).summable hx
    rw [Metric.mem_ball, dist_zero_right] at hxr
    exact norm_linear_le _ (term_nonneg h t (fun _ => hR) m) fun i =>
      norm_diff_le h t hxr.le i m
  refine (hd.congr_fderiv (hasSum_gradient h t w).tsum_eq).hasFDerivWithinAt.congr
    (fun x hx => ?_) ?_
  · exact (hasSum_term u v J t (w := x) hx).tsum_eq.symm
  · exact (hasSum_term u v J t hw).tsum_eq.symm

theorem fderiv_F (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) :
    HasFDerivWithinAt (F u v J t) (linear (slope u v J t w)) (Set.Ici 0) w := by
  have ha := (fderiv_Z h t hw).log (Z_pos h _ _).ne'
  rw [inv_smul_smul₀ (Z_pos h t w).ne'] at ha
  exact ha

theorem deriv_path (h : Network u v J D) (t : E → ℝ) {x : ℝ → V → ℝ} {x' : V → ℝ}
    {s : ℝ} {A : Set ℝ} (hs : s ∈ A) (hn : ∀ r ∈ A, 0 ≤ x r)
    (hx : ∀ i, HasDerivWithinAt (fun r => x r i) (x' i) A s) :
    HasDerivWithinAt (fun r => F u v J t (x r)) (∑ i, slope u v J t (x s) i * x' i) A s := by
  rw [← linear_apply]
  exact (fderiv_F h t (hn s hs)).comp_hasDerivWithinAt s
    (hasDerivWithinAt_pi.mpr hx) (fun _ hr => hn _ hr)

theorem deriv_update (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => F u v J t (Function.update w i z))
      (slope u v J t (Function.update w i s) i) (Set.Ici 0) s := by
  refine (deriv_path h t (A := Set.Ici 0) (x := fun r => Function.update w i r)
    (x' := Pi.single i 1) hs (fun _ hr => update_nonneg hw i hr) (fun j => ?_)).congr_deriv ?_
  · by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Pi.single_eq_same]
      exact (hasDerivAt_id' _).hasDerivWithinAt
    · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      exact (hasDerivAt_const _ _).hasDerivWithinAt
  · rw [sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same, mul_one]
    exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
