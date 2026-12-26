module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Leaf

/-! On a fixed band the smoothed covariances have the same squared
value up to a small error, uniformly once the relative width is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band mem_band Setting)
open Far.Constant (leaf)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k w : ℕ} {ε : ℝ} {x : Site}

theorem leaf_band (hw : 2 ^ (k + 1) ≤ w) (hx : x ∈ band k n) :
    (leaf n w x).support ⊆ band (k + 1) n := by
  intro y hy
  have hr : y - x ∈ box (2 ^ n / w) := by
    apply Ratio.Far.seed_support
    rw [Finsupp.mem_support_iff, ← Ratio.Trace.slide_apply (x := x)]
    exact Finsupp.mem_support_iff.mp hy
  obtain ⟨h1, h2⟩ := mem_band.mp hx
  have h3 : 2 ^ (k + 1) * radius (y - x) ≤ 2 ^ n :=
    (Nat.mul_le_mul hw (radius_le.mpr hr)).trans (Nat.mul_div_le _ _)
  have h4 : radius y ≤ radius (y - x) + radius x := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Growth.radius_cast, Growth.radius_cast, Growth.radius_cast]
    linarith [norm_sub_norm_le y x]
  have h5 : radius x ≤ radius y + radius (y - x) := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Growth.radius_cast, Growth.radius_cast, Growth.radius_cast]
    linarith [(abs_le.mp (abs_norm_sub_norm_le y x)).1]
  have h6 : radius (y - x) ≤ 2 ^ k * 2 ^ n := (radius_le.mpr hr).trans
    ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)))
  rw [mem_band, pow_succ]
  rw [pow_succ] at h3
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul_left (2 ^ k) h5]⟩

theorem shift_le {ρ : ℝ} (hρ : 0 < ρ) (hw : 4 / ρ ≤ w)
    {u v : Site} (hu : u ∈ box (2 ^ n / w)) (hv : v ∈ box (2 ^ n / w)) :
    ‖Tensor.point (2 ^ n) (u - v)‖ ≤ ρ := by
  refine (Far.norm_point_le (Nat.two_pow_pos n) (Far.sub_mem_box hu hv)).trans ?_
  have h1 := (div_le_iff₀ hρ).mp hw
  have h2 : (w : ℝ) * ((2 ^ n / w : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast Nat.mul_div_le (2 ^ n) w
  push_cast
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (2 ^ n / w)),
    mul_le_mul_of_nonneg_left h2 hρ.le]

theorem square_close {B δ u v : ℝ} (hB : 0 < B) (hv : 0 ≤ v) (hb : v ≤ B)
    (h : |u - v| ≤ δ) (hδ : δ ≤ 1) : |u ^ 2 - v ^ 2| ≤ δ * (2 * B + 1) := by
  have h1 : |u + v| ≤ 2 * B + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sq_sub_sq, abs_mul, mul_comm]
  exact mul_le_mul h h1 (abs_nonneg _) ((abs_nonneg _).trans h)

theorem squares (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hf : Chain.IsFree i j ν) (hu : Steady i j ν) (k : ℕ) (hε : 0 < ε) :
    ∃ W : ℕ, ∀ w ≥ W, ∀ᶠ n in atTop, ∀ x ∈ band k n,
      |one i j ν n w x ^ 2 - single i j ν n x ^ 2| ≤ ε ∧
      |both i j ν n w x ^ 2 - single i j ν n x ^ 2| ≤ ε := by
  obtain ⟨B, hB, hb⟩ := band_bound h hij hs.amplitude hu k
  let δ := min 1 (ε / (2 * B + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ, hρ, h1⟩ := single_close h hij hs.amplitude hf hu k hδ
  obtain ⟨W, hW⟩ := exists_nat_ge (4 / ρ)
  refine ⟨W, fun w hw => ?_⟩
  have hw' := hW.trans (Nat.cast_le.mpr hw)
  filter_upwards [hb, h1] with n hn h2 x hx
  have h3 {u : ℝ} (hu : |u - single i j ν n x| ≤ δ) :
      |u ^ 2 - single i j ν n x ^ 2| ≤ ε :=
    (square_close hB (single_nonneg h hij n x) (hn x hx).1 hu (min_le_left _ _)).trans
      ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  rw [one_eq h, both_eq h]
  constructor
  · refine h3 (avg_close fun v hv => h2 x hx _ ?_)
    rw [show x - (x + v) = 0 - v by abel]
    exact shift_le hρ hw' (Radial.mem_box_iff.mpr (by simp)) hv
  · refine h3 (avg_close fun u hu => avg_close fun v hv => h2 x hx _ ?_)
    rw [show x - (x + v - u) = u - v by abel]
    exact shift_le hρ hw' hu hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
