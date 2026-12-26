module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Convolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single rescaled bump provides both the cutoffs at infinity and
the approximate identity at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι]

def bump (ι : Type) [Fintype ι] (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ι → ℝ) :=
  ⟨r, 2*r, hr, by linarith⟩

theorem bump_scale (ι : Type) [Fintype ι] {r : ℝ} (hr : 0 < r) :
    ⇑(bump ι r hr) = fun x => bump ι 1 one_pos (r⁻¹ • x) := by
  funext x
  simp only [ContDiffBump.apply, bump, sub_zero, mul_div_cancel_right₀ _ hr.ne',
    mul_one, div_one, inv_one, one_smul]

theorem D_bump [DecidableEq ι] (i : ι) {r : ℝ} (hr : 0 < r) (x : ι → ℝ) :
    D i (bump ι r hr) x = r⁻¹ * D i (bump ι 1 one_pos) (r⁻¹ • x) := by
  let b := bump ι 1 one_pos
  have hf : Differentiable ℝ b := (c1 b.contDiff).differentiable one_ne_zero
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹
  have he := (hf (r⁻¹ • x)).hasFDerivAt.comp x hs
  rw [bump_scale ι hr, D, show fderiv ℝ (fun y => b (r⁻¹ • y)) x = _ from he.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rfl

theorem exists_D_bump_bound [DecidableEq ι] (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (hr : 0 < r) (x : ι → ℝ), r * |D i (bump ι r hr) x| ≤ C := by
  let b := bump ι 1 one_pos
  obtain ⟨C,hC⟩ := (compact_D b.hasCompactSupport i).exists_bound_of_continuous
    (smooth_D b.contDiff i).continuous
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun r hr x => ?_⟩
  rw [D_bump i hr, abs_mul, abs_inv, abs_of_pos hr, mul_inv_cancel_left₀ hr.ne']
  exact hC _

def scale (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def core (ι : Type) [Fintype ι] (n : ℕ) : (ι → ℝ) → ℝ :=
  (bump ι (scale n) (scale_pos n)).normed volume

def region (ι : Type) [Fintype ι] (n : ℕ) : Set (ι → ℝ) :=
  closedBall 0 (2 * scale n)

def size (ι : Type) [Fintype ι] (n : ℕ) : ℝ := volume.real (region ι n)

theorem size_pos (ι : Type) [Fintype ι] (n : ℕ) : 0 < size ι n :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _
    (mul_pos zero_lt_two (scale_pos n))).ne' measure_closedBall_lt_top.ne

theorem compact_region (ι : Type) [Fintype ι] (n : ℕ) : IsCompact (region ι n) :=
  isCompact_closedBall _ _

theorem region_small (ι : Type) [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, region ι n ⊆ ball 0 δ := by
  have ht : Tendsto (fun n => 2 * scale n) atTop (𝓝 0) := by
    simpa using scale_zero.const_mul 2
  exact (ht.eventually_lt_const hδ).mono fun _ hn => closedBall_subset_ball hn

theorem smooth_core (ι : Type) [Fintype ι] (n : ℕ) : ContDiff ℝ ∞ (core ι n) :=
  ContDiffBump.contDiff_normed _

theorem compact_core (ι : Type) [Fintype ι] (n : ℕ) : HasCompactSupport (core ι n) :=
  ContDiffBump.hasCompactSupport_normed _

theorem integral_core (ι : Type) [Fintype ι] (n : ℕ) : ∫ x, core ι n x = 1 :=
  ContDiffBump.integral_normed _

theorem core_tsupport (ι : Type) [Fintype ι] (n : ℕ) : tsupport (core ι n) = region ι n :=
  ContDiffBump.tsupport_normed_eq _

theorem core_bound (n : ℕ) (x : ι → ℝ) :
    |core ι n x| ≤ 2 ^ Module.finrank ℝ (ι → ℝ) / size ι n := by
  let b := bump ι (scale n) (scale_pos n)
  rw [abs_of_nonneg (show 0 ≤ core ι n x from b.nonneg_normed x)]
  exact b.normed_le_div_measure_closedBall_rOut _ 2 le_rfl x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
