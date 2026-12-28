module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Critical.SpinPath

/-! Equicontinuity of off-diagonal point readings in a moving row.
Only the separated upper bound is borrowed from the critical state.
The displacement estimate uses reflection positivity in the heated row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open QFTInfra.Foundation
open Stress (position)
open StatisticalMechanics (free_unique)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

theorem displacement {ρ : ProbabilityMeasure (SpinConfiguration 2)}
    {a : Spacing} {z t C : ℝ} (hr : Drop.Regular ρ) (hz : 0 < z)
    (ht : 0 < t) (hC : 0 < C)
    (hb : ∀ x : Site, t ≤ a.val * (‖x‖ + 1) → z ^ 2 * spinTwoPoint ρ x ≤ C)
    {x y : Site} (hx : 4 * t + 10 * dist (position a y) (position a x) ≤ ‖position a x‖) :
    |z ^ 2 * spinTwoPoint ρ y - z ^ 2 * spinTwoPoint ρ x| ≤
      5 * C / t * dist (position a y) (position a x) := by
  let b := ⌊t / a.val⌋₊
  have ha : 0 < a.val := a.property
  have h₁ : a.val * b ≤ t := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
  have h₂ : t ≤ a.val * (b + 1 : ℝ) := ((div_lt_iff₀' ha).mp (Nat.lt_floor_add_one _)).le
  have hM (v : Site) (hv : (b : ℝ) ≤ dist v 0) : spinTwoPoint ρ v ≤ C / z ^ 2 := by
    rw [dist_zero_right] at hv
    exact (le_div_iff₀' (sq_pos_of_pos hz)).mpr
      (hb v (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_left hv _) ha.le)))
  have hd : dist (position a y) (position a x) = a.val * dist y x := dist_sample_site a y x
  have hn : ‖position a x‖ = a.val * ‖x‖ := norm_sample_site a x
  rw [hd, hn] at hx
  have he : 4 * (b : ℝ) + 10 * dist (y-x) 0 ≤ dist x 0 := by
    rw [dist_sub_eq_dist_add_left, zero_add, dist_zero_right]
    apply le_of_mul_le_mul_left _ ha
    linarith only [h₁, hx]
  have hh := spinTwoPoint_displacement hr.reflection hr.symmetric hr.nonneg
    (by positivity) hM he
  rw [show x + (y - x) = y by abel, dist_sub_eq_dist_add_left, zero_add] at hh
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), hd]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  calc
    _ = 5 * C / (a.val * (b + 1 : ℝ)) * (a.val * dist y x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ht h₂)
      (by positivity)

/-- A common neighborhood for taking the bump average. The row state
and the representative of the center may both move. -/
theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {a : ℕ → Spacing} (ha : Vanishing a) {β : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    {x : ℕ → Site} {X : Point 2} (hX : X ≠ 0)
    (hx : Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ i in atTop, ∀ y : Site, dist (position (a i) y) X ≤ δ →
      |(probeUnit ν S p (a i)).val ^ 2 * spinTwoPoint (XY.freeState (β i)) y -
       (probeUnit ν S p (a i)).val ^ 2 * spinTwoPoint (XY.freeState (β i)) (x i)| ≤ ε := by
  let t := ‖X‖ / 16
  have hX₀ := norm_pos_iff.mpr hX
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨C, hC, hbound⟩ := (Equator.Magnetic.probe_separated hν hS hp).apart t ht
  let δ := min (t / 8) (ε / (2 * (5 * C / t)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb, (Ratio.tendsto_atBot_of_vanishing ha).eventually hbound,
    (tendsto_iff_dist_tendsto_zero.mp hx).eventually_le_const hδ,
    hx.norm.eventually_const_le (show 8 * t < ‖X‖ by unfold t; linarith)]
    with i hi hi' hxi hn y hy
  have hsep (w : Site) (hw : t ≤ (a i).val * (‖w‖ + 1)) :
      (probeUnit ν S p (a i)).val ^ 2 * spinTwoPoint (XY.freeState (β i)) w ≤ C := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hi' w hw)
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact Threshold.free_twoPoint_mono hi.1.le hi.2 w
  have hd : dist (position (a i) y) (position (a i) (x i)) ≤ 2 * δ :=
    (dist_triangle_right _ _ X).trans (by rw [two_mul]; exact add_le_add hy hxi)
  have hsize : δ ≤ t / 8 := min_le_left _ _
  have hsmall : δ * (2 * (5 * C / t)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (displacement (free_regular hi) (probeUnit ν S p (a i)).property ht hC hsep
    (show 4 * t + 10 * dist (position (a i) y) (position (a i) (x i)) ≤
      ‖position (a i) (x i)‖ by linarith only [hd, hsize, hn, ht])).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (by linarith only [hsmall]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
