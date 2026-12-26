module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Order

/-! The second derivative at a single vertex is read from the second
factorial moment of the incoming multiplicity. The series, before division,
is regular also at zero squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D R : ℝ} {w : V → ℝ}

def secondTerm (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (m : Flow E) : ℝ :=
  let n := count u v m i
  rest u v J t w i m * (n * ((n - 1 : ℕ) : ℝ) * w i ^ (n - 1 - 1))

def curvature (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  (∑' m, secondTerm u v J t w i m) / Z u v J t w - slope u v J t w i ^ 2

theorem secondTerm_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V)
    (m : Flow E) : 0 ≤ secondTerm u v J t w i m :=
  mul_nonneg (rest_nonneg h t hw i m)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (hw i) _))

theorem norm_secondTerm_le (h : Network u v J D) (t : E → ℝ)
    {x : V → ℝ} (hx : 0 ≤ x) (i : V) (hR : |w i| ≤ R)
    (hr : ∀ m, |rest u v J t w i m| ≤ rest u v J t x i m) (m : Flow E) :
    ‖secondTerm u v J t w i m‖ ≤ term u v J t (Function.update x i (R+2)) m := by
  let n := count u v m i
  have hn : 0 ≤ (n : ℝ) * ((n-1 : ℕ) : ℝ) := by positivity
  have h0 := (abs_nonneg _).trans hR
  rw [secondTerm, term_update, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn, abs_pow]
  refine mul_le_mul (hr m) ?_ (by positivity) (rest_nonneg h t hx i m)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hR _) hn).trans
    (pow_second_le h0 _)

theorem summable_secondTerm (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    Summable (secondTerm u v J t w i) :=
  (hasSum_term u v J t (update_nonneg hw i
    (show 0 ≤ |w i| + 2 by positivity))).summable.of_norm_bounded
      (norm_secondTerm_le h t hw i le_rfl fun m => (abs_of_nonneg (rest_nonneg h t hw i m)).le)

theorem continuous_curvature (h : Network u v J D) (t : E → ℝ) (i : V) :
    Continuous (fun w => curvature u v J t w i) := by
  have hs : Continuous fun w => ∑' m, secondTerm u v J t w i m := by
    refine continuous_series (f := fun m w => secondTerm u v J t w i m)
      (fun m => (continuous_rest _ _ _ _ _ _).mul
        (continuous_const.mul ((continuous_apply i).pow _))) fun R hR => ?_
    have hx : 0 ≤ (fun _ : V => R) := fun _ => hR
    refine ⟨_, (hasSum_term u v J t (update_nonneg hx i (by positivity : 0 ≤ R + 2))).summable, ?_⟩
    exact fun m _ hw => norm_secondTerm_le h t hx i (abs_apply_le hw i) (abs_rest_le h t hw i) m
  exact (hs.div (continuous_Z _ _ _ _) fun w => (Z_pos h t w).ne').sub
    ((continuous_slope h t i).pow 2)

theorem deriv_diff (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (s : ℝ) (m : Flow E) :
    HasDerivAt (fun z => diff u v J t (Function.update w i z) i m)
      (secondTerm u v J t (Function.update w i s) i m) s := by
  simp only [diff_update, secondTerm, rest_update, Function.update_self]
  refine (((hasDerivAt_id' s).pow (count u v m i - 1)).const_mul
    (rest u v J t w i m * count u v m i)).congr_deriv ?_
  ring

theorem deriv_sum_diff (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (s : ℝ) :
    HasDerivAt (fun z => ∑' m, diff u v J t (Function.update w i z) i m)
      (∑' m, secondTerm u v J t (Function.update w i s) i m) s := by
  let R := |s| + 1
  have hR : 0 ≤ R + 2 := by unfold R; positivity
  have hm := (hasSum_term u v J t (update_nonneg hw i hR)).summable
  have hs : s ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_add_of_pos_right _ zero_lt_one
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m z => diff u v J t (Function.update w i z) i m)
    (g' := fun m z => secondTerm u v J t (Function.update w i z) i m)
    hm Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun m z _ => deriv_diff _ _ _ _ _ _ _ _) (fun m z hz => ?_) hs
    (summable_diff h t _ i) hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  refine norm_secondTerm_le h t hw i ?_ (fun n => ?_) m
  · rw [Function.update_self]
    exact hz.le
  · rw [rest_update, abs_of_nonneg (rest_nonneg h t hw i n)]

theorem deriv_slope (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => slope u v J t (Function.update w i z) i)
      (curvature u v J t (Function.update w i s) i) (Set.Ici 0) s := by
  have hp := (Z_pos h t (Function.update w i s)).ne'
  refine ((deriv_sum_diff h t hw i s).hasDerivWithinAt.fun_div
    (deriv_Z h t hw i hs) hp).congr_deriv ?_
  rw [(hasSum_diff h t _ _).tsum_eq, curvature]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
