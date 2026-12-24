module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Settle
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Temper
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The inputs of the weighted square estimate for the marked potential of a
nonnegative source: the weights of separated sites are rarely all large, and the
average of the potential at the representatives is small in the fourth moment,
continuity/scalar-variance/shell.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Geometry (cube bondsIn)
open Stiffness.Compact (Source bulk Moments Energy Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem isLoose (hs : Span.HasSpan β E ν n) : IsLoose ν.toMeasure (Span.cost β E n) := by
  intro k
  obtain ⟨C, hC⟩ := hs.tail k
  refine ⟨C.toNNReal, fun s h2 f hf => ?_⟩
  have hA : MeasurableSet {σ : SpinConfiguration N | ∀ j, s < Span.cost β E n (f j) σ} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hs.measurable (f j))
  have h1 := hC s h2 f hf
  rw [Retain.shade_real hA fun σ => by simp only [Set.mem_ofPred_eq, Span.cost_cover]] at h1
  rw [← ofReal_measureReal]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (by linarith) _)]
  rfl

theorem inv_le_scale {R l : ℕ} (hR : 1 ≤ R) : (l:ℝ≥0∞)⁻¹ ≤ (R:ℝ≥0∞) / l := by
  rw [← one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast hR) _

theorem scale_le_one {R l : ℕ} (hR : 1 ≤ R) (hl : R ≤ l) : (R:ℝ≥0∞) / l ≤ 1 := by
  have h0 : (l:ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  rw [ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top l), one_mul]
  exact_mod_cast hl

/-- The height is at most one, so the height times the potential has the moments of
the potential. -/
theorem lifted_moderate (hβ : 0 ≤ β) {m : ℕ → ℝ} {R : ℕ} {Q : Finset Site} {g : Site → ℝ} {x : Site}
    (h : Moderate ν.toMeasure m (bulk β E R Q g x)) :
    Moderate ν.toMeasure m fun σ => height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ := by
  refine h.of_le ((Compact.measurable_height_axis hβ
    E.norm_p x).aestronglyMeasurable.mul h.measurable) (.of_forall fun σ => ?_)
  have h1 := Compact.height_mem hβ E.norm_p σ x
  rw [abs_mul, abs_of_nonneg h1.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h1.2

/-- The sum of a nonnegative potential times the height in the fourth moment. -/
theorem exists_total (hβ : 0 ≤ β) (hm : Moments β E ν) (L₀ : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) → ∀ l : ℕ, R ≤ l →
      ∫⁻ σ, (∑ x ∈ box (2 * l), ‖height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ‖ₑ) ^ (4:ℝ)
        ∂ν.toMeasure ≤ ((l:ℝ≥0∞) ^ 3) ^ (4:ℝ) * (C * ((R:ℝ≥0∞) / l) ^ (4:ℝ)) := by
  obtain ⟨C, hC⟩ := smallAverages hβ hm L₀ 4
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  refine ⟨ENNReal.ofReal (8 ^ 4 * C), ENNReal.ofReal_ne_top, fun R hR Q g hg h0 l hl => ?_⟩
  have hl0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  let Y (x : Site) (σ : SpinConfiguration N) : ℝ :=
    height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ
  have hY (x : Site) (σ : SpinConfiguration N) : 0 ≤ Y x σ := mul_nonneg
    (Compact.height_mem hβ E.norm_p σ x).1 (potential_nonneg hβ le_rfl
      (Strip.amplitude_nonneg' _ _) (fun y _ => h0 y) _ x)
  have hYm (x : Site) : Moderate ν.toMeasure m (Y x) := lifted_moderate hβ (hm' R hR Q g hg x)
  let S (σ : SpinConfiguration N) : ℝ := ∑ x ∈ box (2 * l), Y x σ
  have hS (σ) : 0 ≤ S σ := Finset.sum_nonneg fun x _ => hY x σ
  have h1 (σ : SpinConfiguration N) : (∑ x ∈ box (2 * l), ‖Y x σ‖ₑ) ^ (4:ℝ) =
      ENNReal.ofReal ((2 * l) ^ 3) ^ (4:ℝ) * ENNReal.ofReal (|S σ / ((2 * l : ℕ) : ℝ) ^ 3| ^ 4) := by
    have h2 : ∑ x ∈ box (2 * l), ‖Y x σ‖ₑ = ENNReal.ofReal (S σ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hY x σ]
      exact Finset.sum_congr rfl fun x _ => by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hY x σ)]
    rw [h2, ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      abs_of_nonneg (div_nonneg (hS σ) (by positivity)), Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
  have hi : Integrable (fun σ => |S σ / ((2 * l : ℕ) : ℝ) ^ 3| ^ 4) ν.toMeasure := by
    have h3 : MemLp S 4 ν.toMeasure := by
      refine memLp_finsetSum _ fun x _ => ?_
      have h4 := (hYm x).integrable 4
      refine (integrable_norm_rpow_iff (hYm x).measurable (by norm_num) (by norm_num)).mp ?_
      simpa [Real.norm_eq_abs] using h4
    have h5 := (h3.mul_const ((((2 * l : ℕ) : ℝ) ^ 3)⁻¹)).integrable_norm_rpow (by norm_num)
      (by norm_num)
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using h5
  have h2 := hC R hR Q g hg (2 * l) (by omega)
  calc _ = ENNReal.ofReal ((2 * l) ^ 3) ^ (4:ℝ) *
        ENNReal.ofReal (∫ σ, |S σ / ((2 * l : ℕ) : ℝ) ^ 3| ^ 4 ∂ν.toMeasure) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun σ => by positivity),
          ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            ENNReal.ofReal_ne_top)]
        exact lintegral_congr h1
    _ ≤ ENNReal.ofReal ((2 * l) ^ 3) ^ (4:ℝ) *
        ENNReal.ofReal (C * ((R:ℝ) / ((2 * l : ℕ) : ℝ)) ^ 4) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _
    _ = ENNReal.ofReal (((2 * l) ^ 3) ^ 4 * (C * ((R:ℝ) / ((2 * l : ℕ) : ℝ)) ^ 4)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        norm_cast
    _ ≤ ENNReal.ofReal ((l ^ 3) ^ 4 * (8 ^ 4 * C * ((R:ℝ) / l) ^ 4)) := by
        have hC0 : 0 ≤ C * ((R:ℝ) / l) ^ 4 := by
          have h3 := (integral_nonneg fun σ => pow_nonneg (abs_nonneg _) 4).trans
            (hC R hR Q g hg l hl)
          exact h3
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ((2 * (l:ℝ)) ^ 3) ^ 4 * (C * ((R:ℝ) / ((2 * l : ℕ) : ℝ)) ^ 4) =
            (l ^ 3) ^ 4 * (8 ^ 4 * (C * ((R:ℝ) / l) ^ 4)) / 16 := by
          push_cast
          field_simp
          ring
        rw [e]
        have h4 : 0 ≤ ((l:ℝ) ^ 3) ^ 4 * (8 ^ 4 * (C * ((R:ℝ) / l) ^ 4)) := by positivity
        nlinarith
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul' (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hl0, ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
        norm_cast

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
