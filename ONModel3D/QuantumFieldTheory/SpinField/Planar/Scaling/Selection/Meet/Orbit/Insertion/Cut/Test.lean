module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Definition
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-! Localizing an all-moment test in any sequence of linearly growing
boxes gives an error summable against every polynomial weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}


open Restart.Layer
open Reading.Orbit renaming weight → stageWeight

theorem small_of_bounds {g : ℕ → regular hk}
    (h : ∀ p : ℕ, 2 ≤ p → ∀ k : ℕ, ∃ C : ℝ,
      ∀ᶠ n in atTop, stageWeight k n * moment p (g n) ≤ C) :
    Small g := by
  intro p hp d
  obtain ⟨C,hC⟩ := h p hp (d+2)
  refine (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < (2:ℕ)))).mul_left C).of_norm_bounded_eventually_nat ?_
  filter_upwards [hC] with n hn
  unfold moment at hn ⊢
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg),
    Nat.cast_add,Nat.cast_one,mul_one_div,le_div_iff₀ (by positivity)]
  unfold stageWeight at hn ⊢
  rw [pow_add,mul_right_comm] at hn
  exact hn

theorem compare_weight (k : ℕ) {D n j : ℕ} (h : n ≤ D*(j+1)) :
    stageWeight k n ≤ ((D:ℝ)+1)^k * stageWeight k j := by
  unfold stageWeight
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h' : (n:ℝ) ≤ D * ((j:ℝ)+1) := by exact_mod_cast h
  rw [add_mul,one_mul]
  exact add_le_add h' (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem by_slices (hk : K.push q = q) (g : regular hk) (p : ℕ) (hp : 2 ≤ p) :
    moment p g ≤ Moment.size hk 0 p g.val := by
  let F (j) := (source hk).slice cubes j g.val
  have hs : Summable (fun j => ‖F j‖) := by
    have hu : Summable (fun j => stageWeight 0 j * ‖F j‖) :=
      (LocalTest.sum 0 (⟨g.val,g.property.1⟩ : rapid hk)).summable
    simpa only [stageWeight,pow_zero,one_mul] using hu
  have ht : HasSum F g.val := by
    refine (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr ?_
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp_rw [F,Sample.sum_slice]
    exact g.property.1.1
  have hm (j) : MemLp (F j) p q.toMeasure :=
    (Moment.slice_moment hk j (regular_moment g p) (by omega)).1
  have hh : Summable (fun j => lpNorm (F j) p q.toMeasure) := by
    simpa only [F,stageWeight,pow_zero,one_mul] using Moment.series hk g 0 p hp
  have hb := (series_lp (by omega : 1 ≤ p) ht.summable hm hh).2
  rw [ht.tsum_eq] at hb
  simpa only [moment,Moment.size,Moment.price,stageWeight,pow_zero,one_mul,F] using hb

theorem crop_close (hk : K.push q = q) (f : regular hk) {D : ℕ} {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop, n ≤ D*(r n+1)) :
    Close (fun n => crop hk (r n) f) (fun _ => f) := by
  refine small_of_bounds fun p hp k => ⟨((D:ℝ)+1)^k * Moment.size hk k p f.val,?_⟩
  filter_upwards [hr] with n hn
  let g := crop hk (r n) f - f
  refine (mul_le_mul_of_nonneg_left (by_slices hk g p hp)
    (zero_le_one.trans (weight_one _ _))).trans ?_
  rw [Moment.size,← tsum_mul_left,Moment.size,← tsum_mul_left]
  refine ((Moment.total hk 0 p hp g).summable.mul_left _).tsum_le_tsum (fun j => ?_)
    ((Moment.total hk k p hp f).summable.mul_left _)
  have he : (source hk).slice cubes j g.val =
      -(if j ≤ r n + 1 then 0 else (source hk).slice cubes j f.val) := by
    change (source hk).slice cubes j ((source hk).localize (cubes.box (r n + 1)) f.val - f.val) = _
    rw [← neg_sub, map_neg, Sample.slice_residual]
  unfold Moment.price
  rw [he,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_neg ..),toReal_eLpNorm,lpNorm_neg]
  split
  · rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),toReal_eLpNorm,lpNorm_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (Moment.price_nonneg hk k p _ _)
  rename_i hj
  rw [show stageWeight 0 j = 1 from pow_zero _,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_weight k (hn.trans
    (Nat.mul_le_mul_left D (by omega : r n + 1 ≤ j+1)))) lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
