module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Total
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Finiteness

/-! The mean square of the potential at the representatives in the retained set,
with the weights of the sites and with further random weights which have all
moments, continuity/variable.md (5). A signed source is the difference of two
nonnegative ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem enorm_sub_sq_le (x y : ℝ) :
    ‖x - y‖ₑ ^ (2:ℝ) ≤ 2 * (‖x‖ₑ ^ (2:ℝ) + ‖y‖ₑ ^ (2:ℝ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖ₑ ‖y‖ₑ (one_le_two (α := ℝ))
  norm_num only [ENNReal.rpow_one] at h
  refine (ENNReal.rpow_le_rpow ?_ zero_le_two).trans h
  rw [sub_eq_add_neg]
  exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])

/-- A signed source as a difference of two nonnegative ones. -/
theorem heft_signed (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : heft β E n t R Q g x σ ≤
      2 * (heft β E n t R Q (fun y => max (g y) 0) x σ +
        heft β E n t R Q (fun y => max (-g y) 0) x σ) := by
  have h : settled β E t R Q g x σ = settled β E t R Q (fun y => max (g y) 0) x σ -
      settled β E t R Q (fun y => max (-g y) 0) x σ := by
    have h1 := Strip.bulk_combine β E R Q (fun y => max (g y) 0) (fun y => max (-g y) 0) 1 (-1)
      (seat β E t σ x) σ
    have h2 : (fun y => 1 * max (g y) 0 + -1 * max (-g y) 0) = g := by
      funext y
      rcases le_total (g y) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    rw [h2, one_mul, neg_one_mul, ← sub_eq_add_neg] at h1
    exact h1
  rw [heft, heft, heft, h]
  refine (mul_le_mul_right (enorm_sub_sq_le _ _) _).trans (le_of_eq ?_)
  ring

theorem source_part {L₀ R : ℕ} {Q : Finset Site} {g : Site → ℝ} (h : Source L₀ R Q g) :
    Source L₀ R Q (fun y => max (g y) 0) ∧ Source L₀ R Q fun y => max (-g y) 0 := by
  refine ⟨⟨h.inside, fun x => ?_⟩, ⟨h.inside, fun x => ?_⟩⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (h.bound x)) zero_le_one
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (h.bound x)) zero_le_one

/-- The mean square with the weights of the sites. -/
theorem exists_heft (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∑ x ∈ box l, ∫⁻ σ, heft β E n t R Q g x σ ∂ν.toMeasure ≤
        (l:ℝ≥0∞) ^ 3 * (C * ((R:ℝ≥0∞) / l) ^ (26/25 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨C, hC, h⟩ := exists_even hβ hm he hs hr L₀
  refine ⟨4 * C, ENNReal.mul_ne_top (by simp) hC, fun R hR Q g hg l hl => ?_⟩
  obtain ⟨h1, h2⟩ := source_part hg
  have hmt {g : Site → ℝ} (hg : Source L₀ R Q g) (x : Site) :
      AEMeasurable (heft β E n t R Q g x) ν.toMeasure :=
    (hs.measurable x).ennreal_ofReal.aemeasurable.mul
      ((hb.moderate (hm' R hR Q g hg) x).measurable.aemeasurable.eNorm.pow_const _)
  calc _ ≤ ∑ x ∈ box l, 2 * (∫⁻ σ, heft β E n t R Q (fun y => max (g y) 0) x σ ∂ν.toMeasure +
        ∫⁻ σ, heft β E n t R Q (fun y => max (-g y) 0) x σ ∂ν.toMeasure) := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (lintegral_mono fun σ => heft_signed R Q g x σ).trans (le_of_eq ?_)
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' (hmt h1 x)]
    _ ≤ 2 * ((l:ℝ≥0∞) ^ 3 * (C * ((R:ℝ≥0∞) / l) ^ (26/25 : ℝ)) +
        (l:ℝ≥0∞) ^ 3 * (C * ((R:ℝ≥0∞) / l) ^ (26/25 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        exact mul_le_mul_right (add_le_add (h R hR Q _ h1 (fun x => le_max_right _ _) l hl)
          (h R hR Q _ h2 (fun x => le_max_right _ _) l hl)) _
    _ = _ := by ring

/-- continuity/variable.md (5) with weights which have all moments. -/
theorem exists_heft_weight (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) (m' : ℕ → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∑ x ∈ box l, ∫⁻ σ, ‖T x σ‖ₑ * heft β E n t R Q g x σ ∂ν.toMeasure ≤
          (l:ℝ≥0∞) ^ 3 * (C * ((R:ℝ≥0∞) / l) ^ (103/100 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨C, hC, h⟩ := exists_heft hβ hm he hs hr L₀
  obtain ⟨C₂, hC₂, h4⟩ := hK.moment (35/34) (by norm_num) (by norm_num)
  let M : ℝ≥0∞ := C₂ + (ENNReal.ofReal (1 + m' ⌈(14000:ℝ)⌉₊) +
    ENNReal.ofReal (1 + Compact.moved b B m ⌈(140:ℝ)⌉₊))
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₂, ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩
  refine ⟨C ^ (199/200 : ℝ) * (27 * M) ^ (1/200 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by simp) hM)), fun R hR Q g hg l hl T hT => ?_⟩
  have hV (x : Site) : Moderate ν.toMeasure (Compact.moved b B m) (settled β E t R Q g x) :=
    hb.moderate (hm' R hR Q g hg) x
  have hc : ((box l).card : ℝ≥0∞) ≤ (l:ℝ≥0∞) ^ 3 * 27 := by
    rw [mul_comm]
    exact_mod_cast card_box_le (hR.trans hl)
  have hmh (x : Site) : AEMeasurable (heft β E n t R Q g x) ν.toMeasure :=
    (hs.measurable x).ennreal_ofReal.aemeasurable.mul
      ((hV x).measurable.aemeasurable.eNorm.pow_const _)
  have hTm (x : Site) : AEMeasurable (fun σ => ‖T x σ‖ₑ) ν.toMeasure :=
    (hT x).measurable.aemeasurable.eNorm
  have h1 (x : Site) : ∫⁻ σ, ‖T x σ‖ₑ ^ (1 / (1 - 199/200) : ℝ) * heft β E n t R Q g x σ
      ∂ν.toMeasure ≤ M := by
    have h2 (σ : SpinConfiguration N) : ‖T x σ‖ₑ ^ (1 / (1 - 199/200) : ℝ) * heft β E n t R Q g x σ ≤
        ENNReal.ofReal (Span.cost β E n x σ) ^ (35/34 : ℝ) +
          (‖T x σ‖ₑ ^ (14000:ℝ) + ‖settled β E t R Q g x σ‖ₑ ^ (140:ℝ)) := by
      have e : (1 / (1 - 199/200) : ℝ) = 200 := by norm_num
      have h3 := mul_le_powers (ENNReal.ofReal (Span.cost β E n x σ))
        (‖T x σ‖ₑ ^ (200:ℝ) * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ))
      have h5 := mul_le_squares (‖T x σ‖ₑ ^ (7000:ℝ)) (‖settled β E t R Q g x σ‖ₑ ^ (70:ℝ))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h3
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h5
      norm_num only at h3 h5
      rw [e, heft, mul_left_comm]
      norm_num only
      exact h3.trans (add_le_add le_rfl h5)
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_left ((hs.measurable x).ennreal_ofReal.pow_const _),
      lintegral_add_left' ((hTm x).pow_const _)]
    exact add_le_add (h4 x) (add_le_add (lintegral_rpow_le (hT x) (by norm_num))
      (lintegral_rpow_le (hV x) (by norm_num)))
  refine (sum_lintegral_weight (box l) (fun x _ => hmh x) (fun x _ => hTm x)
    (θ := 199/200) (by norm_num) (by norm_num) (h R hR Q g hg l hl) (K := 27 * M) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h1 x).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_left hc _
  · refine mul_le_mul_right ?_ _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, mul_right_comm]
    have e : (1 - 199/200 : ℝ) = 1/200 := by norm_num
    rw [e]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge (scale_le_one hR hl)
      (by norm_num)) _

/-- continuity/variable.md (5). -/
theorem smallSquares (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) :
    SmallSquares β E ν n t := by
  intro L₀
  obtain ⟨C, hC, h⟩ := exists_heft hβ hm he hs hr L₀
  refine ⟨C.toReal, fun R hR Q g hg l hl F hF => ?_⟩
  have hl0 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  have hD (x : Site) (σ : SpinConfiguration N) : 0 ≤ Span.cost β E n x σ :=
    zero_le_one.trans (Span.one_le_cost hβ.le E n x σ)
  have h0 (x : Site) (σ : SpinConfiguration N) :
      0 ≤ Span.cost β E n x σ * settled β E t R Q g x σ ^ 2 := mul_nonneg (hD x σ) (sq_nonneg _)
  have h1 (x : Site) (σ : SpinConfiguration N) : ENNReal.ofReal
      (Span.cost β E n x σ * settled β E t R Q g x σ ^ 2) = heft β E n t R Q g x σ := by
    rw [ENNReal.ofReal_mul (hD x σ), heft, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have h2 : ∑ x ∈ F, ∫⁻ σ, heft β E n t R Q g x σ ∂ν.toMeasure ≤
      ENNReal.ofReal (C.toReal * (l:ℝ) ^ 3 * ((R:ℝ) / l) ^ (103/100 : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset hF).trans ((h R hR Q g hg l hl).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_div_of_pos hl0, ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, mul_left_comm, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge
      (scale_le_one hR hl) (by norm_num)) _) _
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans ?_ h2)
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => integral_nonneg (h0 x)]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← h1]
  by_cases hi : Integrable (fun σ => Span.cost β E n x σ * settled β E t R Q g x σ ^ 2) ν.toMeasure
  · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall (h0 x))).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
