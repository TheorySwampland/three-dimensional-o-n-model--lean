module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Square
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The mean square of the potential at the representatives in the retained set,
with the weights of the sites, for a nonnegative source,
continuity/scalar-variance/shell.md (11). Weights above the power 3/2 of the
radius are rare, and the others enter through the moments of their averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Geometry (cube bondsIn box_eq_cube)
open Stiffness.Compact (Source bulk Moments Energy Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The square at the representative of a site with the weight of the site. -/
def heft (β : ℝ) (E : Axes N) (n : ℕ) (t : ℝ) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal (Span.cost β E n x σ) * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ)

theorem heft_split (τ : ℝ) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : heft β E n t R Q g x σ =
      tame (Span.cost β E n) τ x σ * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ) +
        {σ | τ < Span.cost β E n x σ}.indicator (fun σ =>
          ENNReal.ofReal (Span.cost β E n x σ) * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ)) σ := by
  classical
  rw [heft, tame, Set.indicator_apply, Set.indicator_apply]
  by_cases h : Span.cost β E n x σ ≤ τ
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- The powers of the radius at the threshold. -/
theorem threshold_le {l : ℕ} (hl : 1 ≤ l) :
    1 ≤ ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 * ENNReal.ofReal (((l:ℝ) ^ (3/2 : ℝ)) ^ (-(9/5) : ℝ)) ∧
      ENNReal.ofReal (((l:ℝ) ^ (3/2 : ℝ)) ^ (-(7/10) : ℝ)) ≤ ((l:ℝ≥0∞)⁻¹) ^ (26/25 : ℝ) := by
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (0:ℝ) < l := zero_lt_one.trans_le h1
  constructor
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← Real.rpow_mul h0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1:ℝ) ≤ (l:ℝ) ^ (3/10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      _ = (l:ℝ) ^ 3 * (l:ℝ) ^ (3/2 * -(9/5) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h0]
          norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le ?_ 3) (by positivity)
          push_cast
          linarith
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by norm_num), ← Real.rpow_mul h0.le, ← Real.rpow_neg_one, ← Real.rpow_mul h0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))

theorem volume_le (l : ℕ) (hl : 1 ≤ l) : ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 ≤ 27 * (l:ℝ≥0∞) ^ 3 := by
  calc ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 ≤ ((3 * l : ℕ) : ℝ≥0∞) ^ 3 :=
        pow_le_pow_left' (by exact_mod_cast (by omega : 2 * l + 1 ≤ 3 * l)) 3
    _ = _ := by
        push_cast
        ring

/-- The mean square for a nonnegative source. -/
theorem exists_even (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) → ∀ l : ℕ, R ≤ l →
        ∑ x ∈ box l, ∫⁻ σ, heft β E n t R Q g x σ ∂ν.toMeasure ≤
          (l:ℝ≥0∞) ^ 3 * (C * ((R:ℝ≥0∞) / l) ^ (26/25 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨A₁, hA₁, h1⟩ := exists_settled_mean hβ.le hm hr L₀
  obtain ⟨A₂, hA₂, h2⟩ := exists_lean hβ.le hm he hr L₀
  obtain ⟨C₁, hC₁, h3⟩ := fare_moment hr 114
  obtain ⟨C₂, hC₂, h4⟩ := hK.moment (7/4) (by norm_num) (by norm_num)
  obtain ⟨C, hC, h5⟩ := exists_temper (isLoose hs) hs.measurable hK.one_le
    (W := fare β E t) hr.stationary.measurable_weight
    (.of_forall fun σ e => zero_lt_one.trans_le (one_le_fare β E t e σ)) hC₁ h3
    (A := A₁ + A₂) (ENNReal.add_ne_top.mpr ⟨hA₁, hA₂⟩)
  let M : ℝ≥0∞ := C₂ + ENNReal.ofReal (1 + Compact.moved b B m ⌈(70:ℝ)⌉₊)
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₂, ENNReal.ofReal_ne_top⟩
  refine ⟨27 * (C + M), ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hC, hM⟩),
    fun R hR Q g hg h0 l hl => ?_⟩
  have hl1 : 1 ≤ l := hR.trans hl
  let τ := (l:ℝ) ^ (3/2 : ℝ)
  let s : ℝ≥0∞ := (R:ℝ≥0∞) / l
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast hl1) _
  have hV (x : Site) : Moderate ν.toMeasure (Compact.moved b B m) (settled β E t R Q g x) :=
    hb.moderate (hm' R hR Q g hg) x
  have hbox : box l = cube (fun _ => -(l:ℤ)) (2 * l + 1) := box_eq_cube l
  have hcard : ((box l).card : ℝ≥0∞) = ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 := by
    rw [hbox, Geometry.cube_card]
    exact Nat.cast_pow _ 3
  have hl0 : (l:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hl1)
  have k1 := h5 (fun x => settled β E t R Q g x) (fun x => (hV x).measurable.aemeasurable)
    (fun _ => -(l:ℤ)) (2 * l + 1) s τ (Nat.succ_pos _) (scale_le_one hR hl) (threshold_le hl1).1
    (by
      rw [← hbox]
      exact (h1 R hR Q g hg h0 l hl).trans (mul_le_mul_right (mul_le_mul_left le_self_add _) _)) (by
      refine (lintegral_mono fun σ => _root_.sum_le_tsum _).trans ((h2 R hR Q g hg).trans ?_)
      calc A₂ * R = l * (A₂ * s) := by rw [mul_left_comm, ENNReal.mul_div_cancel hl0
            (ENNReal.natCast_ne_top l)]
        _ ≤ _ := mul_le_mul' (by exact_mod_cast (by omega : l ≤ 2 * l + 1))
            (mul_le_mul_left le_add_self _))
  rw [← hbox] at k1
  have k2 (x : Site) : ∫⁻ σ, {σ | τ < Span.cost β E n x σ}.indicator (fun σ =>
      ENNReal.ofReal (Span.cost β E n x σ) * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ)) σ ∂ν.toMeasure ≤
        M * s ^ (26/25 : ℝ) :=
    (lintegral_large (hs.measurable x) (h4 x) (hV x) hτ).trans (mul_le_mul_right
      ((threshold_le hl1).2.trans (ENNReal.rpow_le_rpow (inv_le_scale hR) (by norm_num))) _)
  have hmt (x : Site) : AEMeasurable (fun σ => tame (Span.cost β E n) τ x σ *
      ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ)) ν.toMeasure :=
    (measurable_tame hs.measurable τ x).aemeasurable.mul
      ((hV x).measurable.aemeasurable.eNorm.pow_const _)
  have k3 : ∑ x ∈ box l, ∫⁻ σ, heft β E n t R Q g x σ ∂ν.toMeasure ≤
      ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 * (C * s ^ (26/25 : ℝ)) +
        ((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3 * (M * s ^ (26/25 : ℝ)) := by
    simp only [heft_split τ]
    rw [Finset.sum_congr rfl fun x _ => lintegral_add_left' (hmt x) _, Finset.sum_add_distrib,
      ← lintegral_finsetSum' _ fun x _ => hmt x]
    refine add_le_add k1 ((Finset.sum_le_card_nsmul _ _ _ fun x _ => k2 x).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, hcard]
  refine k3.trans ?_
  rw [← mul_add, ← add_mul]
  refine (mul_le_mul_left (volume_le l hl1) _).trans (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
