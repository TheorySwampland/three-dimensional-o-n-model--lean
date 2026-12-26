module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Marginal

/-! The one-site coefficients, angular slopes, and truncated first moments
are continuous up to every face of the orthant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ}

theorem continuous_coeff (h : Network u v J D) (t : E → ℝ) (i : V) (n : ℕ) :
    Continuous (fun w => coeff u v J t w i n) := by
  let A := (fun m => count u v m i) ⁻¹' {n}
  refine continuous_series (f := fun (m : ↥A) w => rest u v J t w i m.val)
    (fun _ => continuous_rest _ _ _ _ _ _) fun R hR => ?_
  refine ⟨_, (summable_rest u v J t (w := fun _ => R) (fun _ => hR) i).subtype (· ∈ A), ?_⟩
  intro m w hw
  rw [Real.norm_eq_abs]
  exact abs_rest_le h t hw i m.val

theorem continuousOn_coeff (h : Network u v J D) (t : E → ℝ) (i : V) (n : ℕ) :
    ContinuousOn (fun w => coeff u v J t w i n) (Set.Ici 0) :=
  (continuous_coeff h t i n).continuousOn

theorem continuous_slope (h : Network u v J D) (t : E → ℝ) (i : V) :
    Continuous (fun w => slope u v J t w i) := by
  have hs : Continuous fun w => ∑' m, diff u v J t w i m := by
    refine continuous_series (f := fun m w => diff u v J t w i m)
      (fun _ => continuous_diff _ _ _ _ _ _) fun R hR => ?_
    refine ⟨_, (hasSum_term u v J t (w := fun _ => R+1)
      (fun _ => add_nonneg hR zero_le_one)).summable, ?_⟩
    exact fun m _ hw => norm_diff_le h t hw i m
  exact hs.div (continuous_Z _ _ _ _) fun w => (Z_pos h t w).ne'

theorem continuousOn_slope (h : Network u v J D) (t : E → ℝ) (i : V) :
    ContinuousOn (fun w => slope u v J t w i) (Set.Ici 0) :=
  (continuous_slope h t i).continuousOn

theorem continuous_visits (h : Network u v J D) (t : E → ℝ) (i : V) :
    Continuous (fun w => visits u v J t w i) :=
  (continuous_apply i).mul (continuous_slope h t i)

theorem continuous_tail (h : Network u v J D) (t : E → ℝ) (i : V) (K : ℝ) :
    Continuous (fun w => tail u v J t w i K) := by
  let g (m : Flow E) (w : V → ℝ) := if K < count u v m i then diff u v J t w i m else 0
  have hg (m) : Continuous (g m) := by
    unfold g
    split
    · exact continuous_diff _ _ _ _ _ _
    · exact continuous_const
  have hs : Continuous fun w => ∑' m, g m w := by
    refine continuous_series hg fun R hR => ?_
    have hp : 0 ≤ (fun _ : V => R + 1) := fun _ => add_nonneg hR zero_le_one
    refine ⟨_, (hasSum_term u v J t hp).summable, fun m w hw => ?_⟩
    unfold g
    split
    · exact norm_diff_le h t hw i m
    · rw [norm_zero]; exact term_nonneg h t hp m
  refine (((continuous_apply i).mul hs).div (continuous_Z u v J t)
    (fun w => (Z_pos h t w).ne')).congr fun w => ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [div_eq_iff (Z_pos h t w).ne', ← (hasSum_excess h t w i K).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun m => by
    unfold g excess
    split
    · exact mul_diff u v J t w i m
    · rw [mul_zero, mul_zero]

theorem continuousOn_tail (h : Network u v J D) (t : E → ℝ) (i : V) (K : ℝ) :
    ContinuousOn (fun w => tail u v J t w i K) (Set.Ici 0) :=
  (continuous_tail h t i K).continuousOn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
