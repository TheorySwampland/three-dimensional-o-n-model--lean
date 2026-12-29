module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Test

/-! # Rapid limits of expanding observations

Successive differences are supported one layer farther out. Their
absolutely convergent sum gives a regular reading and each weighted
tail is bounded by the full sum of weighted increments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}


open Restart.Layer
open Reading.Orbit renaming weight → stageWeight

theorem limit (f : ℕ → regular hk)
    (hs : ∀ n, Supported (cubes.box n) (f n))
    (h : Small (fun n => f (n+1) - f n)) :
    ∃ g : regular hk, Tendsto (fun n => (f n).val) atTop (𝓝 g.val) ∧
      Close f (fun _ => g) := by
  let d := fun n => f (n+1) - f n
  let F := fun n => (d n).val
  have hw (k) : Summable (fun j => stageWeight k (j+1) * ‖F j‖) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg
      (zero_le_one.trans (weight_one ..)) (norm_nonneg _)) ?_
      ((h 2 le_rfl k).mul_left ((((1:ℕ):ℝ)+1)^k))
    intro j
    rw [← mul_assoc]
    exact mul_le_mul (compare_weight k (n := j+1) (j := j) (D := 1) (by simp))
      (Moment.two_le (le_refl 2) (regular_moment (d j) 2)) (norm_nonneg _)
      (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))
  have hf : Summable (fun j => ‖F j‖) := by
    simpa only [stageWeight,pow_zero,one_mul] using hw 0
  have hl (j) : (source hk).localize (cubes.box (j+1)) (F j) = F j := by
    change (source hk).localize (cubes.box (j+1)) ((f (j+1)).val - (f j).val) = _
    have hh := congrArg ((source hk).localize (cubes.box (j+1))) (hs j)
    rw [Sample.localize_large (source hk) (cubes.increase (Nat.le_succ j))] at hh
    have hi : (source hk).localize (cubes.box (j+1)) (f j).val = (f j).val := hh.symm.trans (hs j)
    rw [map_sub,show (source hk).localize (cubes.box (j+1)) (f (j+1)).val = _ from hs (j+1),hi]
    rfl
  have ht (p : ℕ) (hp : 2 ≤ p) : Summable (fun j => lpNorm (F j) p q.toMeasure) := by
    simpa only [stageWeight,pow_zero,one_mul] using
      (show Summable (fun j => stageWeight 0 j * lpNorm (F j) p q.toMeasure) from h p hp 0)
  have hm : (∑' j, F j) ∈ regular hk := by
    refine ⟨rapid_series hk (N := fun j => j+1) hl hf hw,fun p => ?_⟩
    by_cases hp : 2 ≤ p
    · exact (series_lp (by omega : 1 ≤ p) hf.of_norm
        (fun j => regular_moment (d j) p) (ht p hp)).1
    exact (Lp.memLp _).mono_exponent (by exact_mod_cast (show p ≤ 2 by omega))
  let g : regular hk := ⟨(f 0).val + ∑' j, F j,(regular hk).add_mem (f 0).property hm⟩
  have he (n) : ∑ j ∈ range n, F j = (f n).val - (f 0).val :=
    sum_range_sub (fun j => (f j).val) n
  refine ⟨g,?_,small_of_bounds ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mp (by
      have ht' := tendsto_sub_nhds_zero_iff.mpr hf.of_norm.hasSum.tendsto_sum_nat
      refine ht'.congr ?_
      intro n
      simp only [he]
      exact sub_sub _ _ _)
  intro p hp k
  let a (j) := stageWeight k j * moment p (d j)
  have ha : Summable a := h p hp k
  have ha' (j) : 0 ≤ a j :=
    mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg
  refine ⟨∑' j, a j,Eventually.of_forall fun n => ?_⟩
  have hu : (f n - g).val = -(∑' j, F (j+n)) := by
    change (f n).val - ((f 0).val + ∑' j, F j) = _
    rw [← hf.of_norm.sum_add_tsum_nat_add n,he,← add_assoc,add_sub_cancel,← sub_sub,sub_self,zero_sub]
  rw [Pi.sub_apply,moment,hu,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_neg ..),
    toReal_eLpNorm,lpNorm_neg]
  have ht' := (summable_nat_add_iff n).mpr (ht p hp)
  have hL := (series_lp (by omega : 1 ≤ p) ((summable_nat_add_iff n).mpr hf.of_norm)
    (fun j => regular_moment (d (j+n)) p) ht').2
  refine (mul_le_mul_of_nonneg_left hL (zero_le_one.trans (weight_one ..))).trans ?_
  rw [← tsum_mul_left]
  have hi : Function.Injective (fun j : ℕ => j+n) := fun _ _ hj => Nat.add_right_cancel hj
  refine (ht'.mul_left _).tsum_le_tsum (fun j => ?_) (ha.comp_injective hi) |>.trans
    (tsum_comp_le_tsum_of_inj ha ha' hi)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left n j)) (1:ℝ)) k) lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
