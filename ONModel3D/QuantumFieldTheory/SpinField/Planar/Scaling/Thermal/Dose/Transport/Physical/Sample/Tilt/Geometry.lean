module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Coordinate cuts, separation and tracked even displacements in
physical units along a prescribed integer realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}

def spacing (n : ℕ) : ℝ := (n:ℝ)⁻¹

def cut (s : ℝ) (n : ℕ) : ℤ := ⌊s*n⌋₊

def offset (s : ℝ) (n : ℕ) : ℤ := ⌊s / (2*spacing n)⌋

theorem spacing_pos (hn : Tendsto N l atTop) :
    ∀ᶠ i in l, 0 < spacing (N i) := by
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact inv_pos.mpr (Nat.cast_pos.mpr hi)

theorem spacing_limit (hn : Tendsto N l atTop) :
    Tendsto (fun i => spacing (N i)) l (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop

theorem level_limit (hn : Tendsto N l atTop) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => spacing (N i)*(cut s (N i):ℝ)) l (𝓝 s) := by
  simpa only [spacing,cut,Int.cast_natCast,div_eq_inv_mul] using
    Delete.Exterior.radius_limit hn hs

theorem gap_limit (hn : Tendsto N l atTop) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun i => spacing (N i)*((cut t (N i):ℝ)-cut s (N i))) l (𝓝 (t-s)) := by
  simpa only [mul_sub] using (level_limit hn ht).sub (level_limit hn hs)

theorem offset_limit (hn : Tendsto N l atTop) (s : ℝ) :
    Tendsto (fun i => 2*spacing (N i)*offset s (N i)) l (𝓝 s) := by
  have ht := (tendsto_const_nhds (x := s)).sub ((spacing_limit hn).const_mul 2)
  rw [mul_zero,sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [spacing_pos hn] with i hi
    have hp : 0 < 2*spacing (N i) := by positivity
    have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (s / (2*spacing (N i))))
    unfold offset
    linarith
  filter_upwards [spacing_pos hn] with i hi
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (Int.floor_le _)

@[simp] theorem offset_zero (n : ℕ) : offset 0 n = 0 := by simp [offset]

theorem offset_small (hn : Tendsto N l atTop) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    ∀ᶠ i in l, cut s (N i) ≤ 2 * offset t (N i) := by
  filter_upwards [spacing_pos hn, (level_limit hn hs).eventually_lt (offset_limit hn t) ht]
    with i hi hz
  have hh : spacing (N i)*(cut s (N i):ℝ) < spacing (N i)*(2 * (offset t (N i):ℝ)) := by
    linarith only [hz]
  exact_mod_cast ((mul_lt_mul_iff_right₀ hi).mp hh).le

theorem cut_mono {s t : ℝ} (h : s ≤ t) (n : ℕ) : cut s n ≤ cut t n :=
  Int.ofNat_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem cut_pos (hn : Tendsto N l atTop) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ i in l, 0 < cut s (N i) := by
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually_gt_atTop 0] with i hi
  exact Int.ofNat_lt.mpr hi

theorem cut_bound {s t : ℝ} (hs : 0 < s) (h : 32*s ≤ t) (n : ℕ) :
    32 * cut s n ≤ cut t n := by
  have hh : 32*⌊s*n⌋₊ ≤ ⌊t*n⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 32)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  unfold cut
  exact_mod_cast hh

theorem price_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ 32*w ≤ s ∧ 32*w ≤ t := by
  refine ⟨min 1 (min (s/32) (t/32)),by positivity,min_le_left ..,?_,?_⟩
  · exact (le_div_iff₀' (by norm_num : (0:ℝ) < 32)).mp
      ((min_le_right ..).trans (min_le_left ..))
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 32)).mp
    ((min_le_right ..).trans (min_le_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
