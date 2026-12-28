module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass the common-sign bound to the strict threshold of a detector.
No continuity set or atom-free assumption is made at the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Reset

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample rim signed record labels label_eq restrict)
open Colour (Leg)
open Wall (Detector)
open XY.Current (internalBonds mem_internal)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (refl symm trans)
open scoped Classical Topology

variable {A Λ : Finset Site} {w : BondState A} {ω : Sample} {σ : SpinConfiguration 2}
  {x y z : Site} {k : Leg} {i : Fin 2} {t : ℝ} {n : ℕ}

open Stress.Fixed.Gap.Arm.Band (subtable preserve)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Delete.Single (Reflection)
open NonGaussian (betaChi)

open LayerBridge.Twist (average graphWeight continuous_graphWeight graphWeight_pos)
open Delete.Single (read continuous_read read_average field mean coord_flip)
open Stress.Fixed.Gap.Arm (kernel kernel_nonneg continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored (flip flip_preserving continuous_flip)

open Delete.Bond (chance)
open Wall (vacuum)

private def cut (r : ℝ) : ℝ := if 1 / 3 < r then 1 else 0

private theorem chance_eq (A : Finset Site) (D : Detector) (k : Leg)
    (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) :
    chance critical (event A D k t n) σ = average_score A D k t n cut σ := by
  let S := Finset.univ.filter fun w : BondState A =>
    Two w k.1 t n ∧ 1 / 3 < score D k t n w σ
  let F (w : BondState A) := restrict A ⁻¹' {w}
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro u _ v _ hu
    exact Set.disjoint_left.mpr fun ω h h' => hu
      ((show restrict A ω = u from h).symm.trans (show restrict A ω = v from h'))
  have hm (w : BondState A) (_ : w ∈ S) : MeasurableSet (F w) :=
    Delete.Bond.measurable_restrict A (measurableSet_singleton _)
  have he : event A D k t n =ᵐ[Delete.Bond.kernel critical σ] ⋃ w ∈ S, F w := by
    filter_upwards [Delete.Bond.keeps critical σ] with ω hω
    simp [event, F, S, hω]
  change (Delete.Bond.kernel critical σ).real _ = _
  rw [measureReal_congr he, measureReal_biUnion_finset hd hm]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (Delete.Bond.kernel critical σ).real (F w) = kernel w σ := Delete.Bond.critical _ _
  by_cases h : Two w k.1 t n
  · simp [term,cut,h,hw]
  · simp [term,h]

private def ramp (m : ℕ) (r : ℝ) := min 1 (max 0 (m * (r - 1/3)))

private theorem continuous_ramp (m : ℕ) : Continuous (ramp m) := by
  unfold ramp
  fun_prop

private theorem ramp_nonneg (m : ℕ) (r : ℝ) : 0 ≤ ramp m r :=
  le_min zero_le_one (le_max_left ..)

private theorem ramp_zero {r : ℝ} (h : ¬ 1 / 3 < r) (m : ℕ) : ramp m r = 0 := by
  rw [ramp,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (sub_nonpos.mpr (not_lt.mp h))),min_eq_right zero_le_one]

private theorem ramp_limit (r : ℝ) : Tendsto (fun m => ramp m r) atTop (𝓝 (cut r)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : 1 / 3 < r
  · have h' := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)
    filter_upwards [h'.eventually_ge_atTop 1] with m hm
    rw [cut,ite_eq_left h,ramp,min_eq_left (hm.trans (le_max_right ..))]
  · exact .of_forall fun m => by
      change cut r = ramp m r
      rw [cut,ite_eq_right h,ramp_zero h]

private theorem tends (A : Finset Site) (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) :
    Tendsto (fun m => ∫ σ, average_score A D k t n (ramp m) σ ∂vacuum) atTop
      (𝓝 (plain.toMeasure.real (event A D k t n))) := by
  rw [plain, Delete.Bond.event_probability _ _ (measurable_event ..)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun m => (continuous_average_score _ _ _ _ _ (continuous_ramp m)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro m
    refine .of_forall fun σ => ?_
    have ht (w : BondState A) : term D k t n (ramp m) w σ ∈ Set.Icc (0 : ℝ) 1 := by
      unfold term
      split
      · exact ⟨ramp_nonneg .., min_le_left ..⟩
      · exact ⟨le_rfl,zero_le_one⟩
    have hh : 0 ≤ average_score A D k t n (ramp m) σ :=
      Finset.sum_nonneg fun w _ => mul_nonneg (ht w).1 (kernel_nonneg w σ)
    rw [Real.norm_of_nonneg hh]
    exact (Finset.sum_le_sum fun w _ => mul_le_of_le_one_left (kernel_nonneg w σ)
      (ht w).2).trans_eq (Stress.Fixed.Gap.Arm.sum_kernel A σ)
  · refine .of_forall fun σ => ?_
    rw [chance_eq]
    refine tendsto_finsetSum _ fun w _ => ?_
    by_cases h : Two w k.1 t n
    · simp only [term, ite_eq_left h]
      exact (ramp_limit _).mul_const _
    · simp only [term, ite_eq_right h, zero_mul]
      exact tendsto_const_nhds

theorem fair (hs : sites t n ⊆ A) (D : Detector) (k : Leg) :
    plain.toMeasure.real (event A D k t n) ≤ 4 * vacuum.real (D.high t n) := by
  refine le_of_tendsto' (tends A D k t n) fun m => ?_
  have hm : MeasurableSet (D.high t n) :=
    measurableSet_lt measurable_const (D.continuous t n).measurable
  refine (vacuum_bound hs D k (continuous_ramp m) (ramp_nonneg m)).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_indicator_one hm]
  refine integral_mono (((continuous_ramp m).comp (D.continuous t n)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((integrable_const _).indicator hm) fun σ => ?_
  by_cases h : σ ∈ D.high t n
  · rw [Set.indicator_of_mem h]
    exact min_le_left ..
  · rw [Set.indicator_of_notMem h, ramp_zero h]

end Reset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
