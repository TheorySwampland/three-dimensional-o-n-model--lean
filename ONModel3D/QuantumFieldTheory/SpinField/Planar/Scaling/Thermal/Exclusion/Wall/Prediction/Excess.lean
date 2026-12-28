module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step

/-! An equivalent criterion stated entirely in terms of one measured
wall prediction. The best bounded local approximation is attained by
clipping that prediction on its own wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed (prediction gibbsAverage IsBoundedObservable)
open Stress.Fixed.Construction (freeCube cubeWall prediction_wall wall_dependsOn)
open Stress.Fixed.Construction.Trim (clip clip_bound clip_error bounded_clip residual)

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {n : ι → ℕ} {F : Probe} {D ε : ℝ} {r : ℕ}

def excess (F : Probe) (r : ℕ) (D : ℝ) : ℝ :=
  ∫ σ, max 0 (|gibbsAverage (box (r - 1)) F σ| - D) ∂(freeCube r).toMeasure

private theorem clip_gap (hD : 0 ≤ D) (z : ℝ) :
    |z - clip D z| = max 0 (|z| - D) := by
  rw [clip_error hD, Stress.Fixed.Construction.Trim.excess]
  by_cases h : D < |z|
  · rw [ite_eq_left h, mul_one, mul_one, max_eq_right (sub_nonneg.mpr h.le)]
  · rw [ite_eq_right h, mul_zero, mul_zero, sub_zero, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

theorem approx_iff (hr : 0 < r) (hf : IsBoundedObservable F)
    (hd : DependsOn F (box r : Set Site)) (hD : 0 ≤ D) :
    Approx F r ε D ↔ excess F r D ≤ ε := by
  let Z := gibbsAverage (box (r - 1)) F
  let H := fun σ => clip D (Z σ)
  have hz : IsBoundedObservable Z := hf.gibbsAverage _
  have hh : IsBoundedObservable H := bounded_clip hD hz.1
  have hw : DependsOn H (cubeWall r : Set Site) :=
    fun _ _ he => congrArg (clip D) (wall_dependsOn hr hf.1 hd he)
  have he : prediction (F - H) r = excess F r D := by
    rw [residual hf hh hw]
    simp only [H, Z, clip_gap hD, excess]
  refine ⟨?_, fun h => ⟨H, hh.1, hw.mono (Finset.coe_subset.mpr Finset.sdiff_subset),
    fun _ => clip_bound hD _, he.trans_le h⟩⟩
  rintro ⟨G,hg,_,hb,ha⟩
  have hG : IsBoundedObservable G := ⟨hg,D,hb⟩
  refine le_trans ?_ ha
  rw [← he, residual hf hh hw, prediction_wall (hf.sub hG).1]
  refine integral_mono ((hz.sub hh).integrable (freeCube r)).abs
    (((hf.sub hG).gibbsAverage _).integrable (freeCube r)).abs fun σ => ?_
  let μ := (updateLaw NonGaussian.betaChi (box (r-1)) σ).toMeasure
  have hG' : |∫ τ, G τ ∂μ| ≤ D := by
    rw [← Real.norm_eq_abs]
    simpa [μ] using norm_integral_le_of_norm_le_const (μ := μ) (f := G)
      (Filter.Eventually.of_forall fun τ => by simpa using hb τ)
  change |Z σ - clip D (Z σ)| ≤ |∫ τ, (F - G) τ ∂μ|
  rw [clip_gap hD, integral_sub' (hf.integrable _) (hG.integrable _)]
  have hu := abs_sub_abs_le_abs_sub (Z σ) (∫ τ, G τ ∂μ)
  exact max_le (abs_nonneg _) ((sub_le_sub_left hG' _).trans hu)

/-- Uniform integrability of the normalized scalar heat prediction in
its own free fourfold cube, at every fixed positive physical radius. -/
def Tight (l : Filter ι) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ι → ℕ) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ i in l,
    excess (normalized ν (n i)) ⌊ρ * (n i : ℝ)⌋₊ D ≤ ε

theorem normalized_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (N : ℕ) :
    IsBoundedObservable (normalized ν N) :=
  IsBoundedObservable.of_continuous ((Unit.U ν 0).continuous.div_const _)

theorem normalized_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (N : ℕ)
    (hr : 0 < r) : DependsOn (normalized ν N) (box r : Set Site) := by
  have h₀ : (0 : Site) ∈ box r := Critical.mem_box_norm.mpr (by simp)
  have h₁ : target (0,0) ∈ box r := by
    rw [← Nat.sub_add_cancel (show 1 ≤ r from hr)]
    exact (Pressure.step_mem_box_succ (Critical.mem_box_norm.mpr (by simp)) 0).1
  intro σ τ hστ
  simp only [normalized, Unit.U, ContinuousMap.sub_apply, ContinuousMap.const_apply, bondValue_apply, hστ _ h₀, hστ _ h₁]

theorem axis_iff (hn : Tendsto n l atTop) : Axis l ν n ↔ Tight l ν n := by
  unfold Axis Tight
  refine forall_congr' fun ρ => forall_congr' fun hρ => forall_congr' fun ε =>
    forall_congr' fun _ => exists_congr fun D => and_congr_right fun hD => ?_
  apply Filter.eventually_congr
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually
    (eventually_gt_atTop 0)] with i hi
  exact approx_iff hi (normalized_bounded ν (n i)) (normalized_local ν (n i) hi) hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
