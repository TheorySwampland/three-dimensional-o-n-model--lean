module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cutoff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-! A series of cylinder readings remains rapidly local if the
ordinary cost summed at each polynomial support weight is finite.
No uniform bound on the word representatives is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A}

open Reading.Orbit renaming weight → stageWeight
open LocalTest (regular rapid)

variable (hk : K.push q = q)

theorem supported_layer {f : Hilbert q} {N j : ℕ}
    (hf : (source hk).localize (cubes.box N) f = f) (hj : N < j) :
    (source hk).slice cubes j f = 0 := by
  have he := (source hk).slice_localize cubes N j f
  rw [hf,ite_eq_right hj.not_ge] at he
  exact he

theorem supported_converges {f : Hilbert q} {N : ℕ}
    (hf : (source hk).localize (cubes.box N) f = f) :
    Tendsto (fun j => (source hk).localize (cubes.box j) f) atTop (𝓝 f) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  exact (congrArg ((source hk).localize (cubes.box j)) hf).symm.trans
    ((source hk).localize_large (cubes.increase hj) f |>.trans hf) |>.symm

theorem supported_regular {f : Hilbert q} {N : ℕ}
    (hf : (source hk).localize (cubes.box N) f = f) : f ∈ regular hk := by
  refine ⟨LocalTest.of_summable (supported_converges hk hf) (fun k => ?_),fun p => ?_⟩
  · refine summable_of_ne_finset_zero (s := range (N+1)) fun j hj => ?_
    have hh : N < j := Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hj))
    rw [Sample.amount,supported_layer hk hf hh,map_zero,norm_zero,mul_zero]
  simpa only [hf] using LocalTest.local_moment hk (cubes.box N) f p

theorem supported_cost {f : Hilbert q} {N : ℕ}
    (hf : (source hk).localize (cubes.box N) f = f) (k J : ℕ) :
    (∑ j ∈ range J, stageWeight k j * ‖(source hk).slice cubes j f‖) ≤
      stageWeight (k+1) N * ‖f‖ := by
  let a (j : ℕ) := stageWeight k j * ‖(source hk).slice cubes j f‖
  have ha (j) : 0 ≤ a j :=
    mul_nonneg (zero_le_one.trans (weight_one _ _)) (norm_nonneg _)
  have he : (∑ j ∈ range J, a j) ≤ ∑ j ∈ range (N+1), a j := by
    rcases le_total J (N+1) with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => ha i)
    refine (sum_subset (range_mono h) fun j _ hj => ?_).symm.le
    unfold a
    rw [supported_layer hk hf (Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hj))),
      norm_zero,mul_zero]
  refine he.trans ((sum_le_card_nsmul _ _ (stageWeight k N * ‖f‖) (fun j hj => ?_)).trans_eq ?_)
  · have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add hj' (le_refl (1:ℝ))) k)
      (slice_norm hk j f) (norm_nonneg _) (zero_le_one.trans (weight_one ..))
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Orbit.weight,Orbit.weight,pow_succ']
  ring

theorem rapid_series {F : ℕ → Hilbert q} {N : ℕ → ℕ}
    (hf : ∀ r, (source hk).localize (cubes.box (N r)) (F r) = F r)
    (hs : Summable (fun r => ‖F r‖))
    (hw : ∀ k, Summable (fun r => stageWeight k (N r) * ‖F r‖)) :
    (∑' r, F r) ∈ rapid hk := by
  have ht : Tendsto (fun j => (source hk).localize (cubes.box j) (∑' r, F r)) atTop
      (𝓝 (∑' r, F r)) := by
    simp_rw [ContinuousLinearMap.map_tsum _ hs.of_norm]
    exact tendsto_tsum_of_dominated_convergence hs (fun r => supported_converges hk (hf r))
      (.of_forall fun j r => (source hk).localize_norm (cubes.box j) (F r))
  refine LocalTest.of_summable ht fun k =>
    summable_of_sum_range_le (fun j =>
      mul_nonneg (zero_le_one.trans (weight_one k j)) (norm_nonneg _))
      (c := ∑' r, stageWeight (k+1) (N r) * ‖F r‖) fun J => ?_
  let P (u : Hilbert q) := ∑ j ∈ range J, stageWeight k j * ‖(source hk).slice cubes j u‖
  have hP : Continuous P := continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((source hk).slice cubes j).continuous.norm
  refine le_of_tendsto' ((hP.tendsto _).comp hs.of_norm.hasSum.tendsto_sum_nat) fun n => ?_
  change P (∑ r ∈ range n, F r) ≤ _
  have hn := (hw (k+1)).sum_le_tsum (range n) (fun r _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (norm_nonneg _))
  refine le_trans ?_ hn
  refine le_trans ?_ (sum_le_sum fun r _ => supported_cost hk (hf r) k J)
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [map_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (zero_le_one.trans (weight_one ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
