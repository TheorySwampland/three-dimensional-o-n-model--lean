module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model

/-! The two surface derivatives of the log partition function,
ising-ii/center.md, lines 20–35, and os/vector/bridge.md, lines 40–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} {N : ℕ+} {U : (I → Spin N) → ℝ}

theorem abs_projection_le [Fintype I] (f : I → ℝ) (j : Fin N) (σ : I → Spin N) :
    |projection f j σ| ≤ ∑ i, |f i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (σ i).val j).trans_eq (norm_eq_of_mem_sphere (σ i))

variable [Fintype E] (u v : E → I) (J : E → ℝ)

theorem continuous_exchange (N : ℕ+) : Continuous (exchange (N := N) u v J) :=
  continuous_finsetSum _ fun e _ =>
    ((continuous_subtypeVal.comp (continuous_apply (u e))).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (v e)))).const_mul (J e)

variable [Fintype I] (j : Fin N) (f g : I → ℝ)

theorem continuous_field (t s : ℝ) (hU : Continuous U) :
    Continuous (field u v J j f g t s U) :=
  (((continuous_exchange u v J N).add hU).add
    ((continuous_projection f j).const_mul t)).add ((continuous_projection g j).const_mul s)

theorem pressure_deriv (hU : Continuous U) (t s : ℝ) :
    HasDerivAt (fun r => pressure u v J j f g U r s)
      (mean (field u v J j f g t s U) (projection f j)) t := by
  have h := log_partition_deriv (((continuous_exchange u v J N).add hU).add
    ((continuous_projection g j).const_mul s)) (continuous_projection f j) t
  simpa only [Pi.add_apply, add_right_comm _ (s * _)] using! h

theorem projection_deriv (hU : Continuous U) (t s : ℝ) :
    HasDerivAt (fun r => mean (field u v J j f g t r U) (projection f j))
      (covariance (field u v J j f g t s U) (projection f j) (projection g j)) s :=
  mean_deriv (((continuous_exchange u v J N).add hU).add
    ((continuous_projection f j).const_mul t)) (continuous_projection f j)
    (continuous_projection g j) s

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
