module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Signed
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Rate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The four terms of the energy of a shell, on a box of radius 6 l and with random
weights which have all moments: the mean square, the replacement, the jump times
the value and the slope times the value,
continuity/variable.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem dense_mono {R l : ℕ} : dense R (6 * l) ≤ dense R l := by
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_left ?_ _) (by norm_num)
  exact_mod_cast (by omega : l ≤ 6 * l)

theorem volume_six (l : ℕ) (C : ℝ≥0∞) {R : ℕ} : ((6 * l : ℕ) : ℝ≥0∞) ^ 3 * (C * dense R (6 * l)) ≤
    (l:ℝ≥0∞) ^ 3 * (216 * C * dense R l) := by
  calc _ ≤ ((6 * l : ℕ) : ℝ≥0∞) ^ 3 * (C * dense R l) :=
        mul_le_mul_right (mul_le_mul_right dense_mono _) _
    _ = _ := by
        push_cast
        ring

theorem bond_near (x : Site) (k : Fin 3) : ((x, k) : LatticeBond) ∈ Span.near x := by
  have h (j : Fin 3) : (Pi.single k 1 : Site) j = 0 ∨ (Pi.single k 1 : Site) j = 1 := by
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  refine Span.mem_near_iff.mpr ⟨fun j => by simp, fun j => ?_⟩
  simp only [target, Pi.add_apply, add_sub_cancel_left]
  rcases h j with h | h <;> rw [h] <;> simp

theorem moderate_one : Moderate ν.toMeasure (fun _ => 1) fun _ : SpinConfiguration N => (1:ℝ) :=
  ⟨aestronglyMeasurable_const, fun q => by simp, fun q => by simp⟩

/-- A square against the square of the difference. -/
theorem enorm_sq_le (x y : ℝ) :
    ‖x‖ₑ ^ (2:ℝ) ≤ 2 * (‖y‖ₑ ^ (2:ℝ) + ‖x - y‖ₑ ^ (2:ℝ)) := by
  have h := enorm_sub_sq_le y (y - x)
  rwa [sub_sub_cancel, ← neg_sub x y, eNorm_neg] at h

theorem card_six {l : ℕ} (hl : 1 ≤ l) : (box (6 * l)).card ≤ 5832 * l ^ 3 :=
  (card_box_le (by omega)).trans_eq (by ring)

section

variable (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (hs : Span.HasSpan β E ν n)
  (hr : Retain.HasRetainedSet β E ν t)
include hβ hm he hs hr

/-- The mean square with the weights of the sites. -/
theorem exists_heft_six (L₀ : ℕ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ * heft β E n t R Q g x σ ∂ν.toMeasure ≤
          (l:ℝ≥0∞) ^ 3 * (C * dense R l) := by
  obtain ⟨C, hC, h⟩ := exists_heft_weight hβ hm he hs hr L₀ m'
  exact ⟨216 * C, ENNReal.mul_ne_top (by simp) hC, fun R hR Q g hg l hl T hT =>
    (h R hR Q g hg (6 * l) (by omega) T hT).trans (volume_six l C)⟩

/-- The mean square. -/
theorem exists_first (L₀ : ℕ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ * ‖settled β E t R Q g x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure ≤
          (l:ℝ≥0∞) ^ 3 * (C * dense R l) := by
  obtain ⟨C, hC, h⟩ := exists_heft_six hβ hm he hs hr L₀ m'
  refine ⟨C, hC, fun R hR Q g hg l hl T hT => le_trans (Finset.sum_le_sum fun x _ =>
    lintegral_mono fun σ => mul_le_mul_right ?_ _) (h R hR Q g hg l hl T hT)⟩
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Span.one_le_cost hβ.le E n x σ)

/-- The replacement. -/
theorem exists_second (L₀ : ℕ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∀ b : Site → LatticeBond, (∀ x, b x ∈ Span.near x) →
          ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ *
            ‖posted β E n R Q g (b x) σ - settled β E t R Q g x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure ≤
              (l:ℝ≥0∞) ^ 3 * (C * sparse R l) := by
  obtain ⟨C, hC, h⟩ := exists_change hβ hm he hs hr L₀ 5832 m'
  exact ⟨C, hC, fun R hR Q g hg l hl T hT b hb =>
    h R hR Q g hg l (hR.trans hl) T hT _ (card_six (hR.trans hl)) b hb⟩

/-- The difference at two bonds near a site times the value at the site. -/
theorem exists_third (L₀ : ℕ) (m' : ℕ → ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∀ b b' : Site → LatticeBond, (∀ x, b x ∈ Span.near x) → (∀ x, b' x ∈ Span.near x) →
          ∑ x ∈ box (6 * l), ∫⁻ σ, ‖T x σ‖ₑ * (‖posted β E n R Q g (b x) σ -
            posted β E n R Q g (b' x) σ‖ₑ * ‖settled β E t R Q g x σ‖ₑ) ∂ν.toMeasure ≤
              C * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b₀, B₀, hb₀⟩ := exists_nearby hr
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_energy hβ.le hm he L₀
  obtain ⟨C₂, hC₂, h2⟩ := exists_heft_six hβ hm he hs hr L₀ fun q => m' (2 * q) + m' (2 * q)
  let c := ((box (Span.reach n)).card : ℝ≥0∞)
  have hp {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1/2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  refine ⟨K * ((c * C₁) ^ (1/2 : ℝ) * C₂ ^ (1/2 : ℝ)), ENNReal.mul_ne_top hK.finite
    (ENNReal.mul_ne_top (hp (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC₁)) (hp hC₂)),
    fun R hR Q g hg l hl T hT b b' hb hb' => ?_⟩
  have hU (x : Site) : AEMeasurable (bulk β E R Q g x) ν.toMeasure :=
    (hm' R hR Q g hg x).measurable.aemeasurable
  let H (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ :=
    window (Span.reach n) (fun e => rise (conductance β E) (fun x => bulk β E R Q g x σ) e σ) x
  let G (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ :=
    ‖T x σ * T x σ‖ₑ * heft β E n t R Q g x σ
  have hH (x : Site) : AEMeasurable (H x) ν.toMeasure := hK.aemeasurable_window hU x
  have hG (x : Site) : AEMeasurable (G x) ν.toMeasure :=
    ((hT x).measurable.mul (hT x).measurable).aemeasurable.eNorm.mul
      ((hs.measurable x).ennreal_ofReal.aemeasurable.mul
        ((hb₀.moderate (hm' R hR Q g hg) x).measurable.aemeasurable.eNorm.pow_const _))
  have h3 (x : Site) : ∀ᵐ σ ∂ν.toMeasure, ‖T x σ‖ₑ * (‖posted β E n R Q g (b x) σ -
      posted β E n R Q g (b' x) σ‖ₑ * ‖settled β E t R Q g x σ‖ₑ) ≤
        K * (H x σ ^ (1/2 : ℝ) * G x σ ^ (1/2 : ℝ)) := by
    filter_upwards [hK.bond] with σ hσ
    have h4 := hσ (fun x => bulk β E R Q g x σ) x (b x) (hb x) (b' x) (hb' x)
    have h5 : G x σ ^ (1/2 : ℝ) = ‖T x σ‖ₑ * (ENNReal.ofReal (Span.cost β E n x σ) ^ (1/2 : ℝ) *
        ‖settled β E t R Q g x σ‖ₑ) := by
      simp only [G, heft]
      rw [eNorm_mul, ← sq, ← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one]
    rw [h5]
    refine (mul_le_mul_right (mul_le_mul_left h4 _) _).trans (le_of_eq ?_)
    rw [jump, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    ring
  have h6 := hK.sum_window hU (h1 R hR Q g hg) (box (6 * l))
  have h7 := h2 R hR Q g hg l hl (fun x σ => T x σ * T x σ) fun x => (hT x).mul (hT x)
  calc _ ≤ ∑ x ∈ box (6 * l), ∫⁻ σ, K * (H x σ ^ (1/2 : ℝ) * G x σ ^ (1/2 : ℝ)) ∂ν.toMeasure :=
        Finset.sum_le_sum fun x _ => lintegral_mono_ae (h3 x)
    _ = K * ∑ x ∈ box (6 * l), ∫⁻ σ, H x σ ^ (1/2 : ℝ) * G x σ ^ (1/2 : ℝ) ∂ν.toMeasure := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => lintegral_const_mul' _ _ hK.finite
    _ ≤ K * ((c * (C₁ * R)) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * (C₂ * dense R l)) ^ (1/2 : ℝ)) := by
        refine mul_le_mul_right ((sum_lintegral_split _ (fun x _ => hH x) (fun x _ => hG x)
          (by norm_num) (by norm_num) (by norm_num)).trans (mul_le_mul'
            (ENNReal.rpow_le_rpow h6 (by norm_num)) (ENNReal.rpow_le_rpow h7 (by norm_num)))) _
    _ = _ := by
        rw [← mul_assoc c, mul_left_comm _ C₂, ENNReal.mul_rpow_of_nonneg _ (R:ℝ≥0∞) (by norm_num),
          ENNReal.mul_rpow_of_nonneg C₂ _ (by norm_num)]
        ring

/-- The slope of a bond times the value at its representative. -/
theorem exists_fourth (L₀ : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l → ∀ k : Fin 3,
      ∑ x ∈ box (6 * l), ∫⁻ σ, ENNReal.ofReal (conductance β E (x, k) σ) *
        (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ *
          ‖posted β E n R Q g (x, k) σ‖ₑ) ∂ν.toMeasure ≤
            C * ((R:ℝ≥0∞) ^ (1/2 : ℝ) * ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨b₀, B₀, hb₀⟩ := exists_nearby hr
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_energy hβ.le hm he L₀
  obtain ⟨C₂, hC₂, h2⟩ := exists_first hβ hm he hs hr L₀ fun _ => 1
  obtain ⟨C₃, hC₃, h3⟩ := exists_second hβ hm he hs hr L₀ fun _ => 1
  let κ := ENNReal.ofReal (2 * β)
  have hp {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1/2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  refine ⟨C₁ ^ (1/2 : ℝ) * (κ * (2 * (C₂ + C₃))) ^ (1/2 : ℝ), ENNReal.mul_ne_top (hp hC₁)
    (hp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨hC₂, hC₃⟩)))), fun R hR Q g hg l hl k => ?_⟩
  let S := box (6 * l)
  let c (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ := ENNReal.ofReal (conductance β E (x, k) σ)
  let w (x : Site) (σ : SpinConfiguration N) : ℝ := posted β E n R Q g (x, k) σ
  let V (x : Site) (σ : SpinConfiguration N) : ℝ := settled β E t R Q g x σ
  let f (x : Site) (σ : SpinConfiguration N) : ℝ≥0∞ :=
    rise (conductance β E) (fun x => bulk β E R Q g x σ) (x, k) σ
  have hU := hm' R hR Q g hg
  have hw (x : Site) : Moderate ν.toMeasure (Compact.twice m) (w x) := posted_moderate hK hU (x, k)
  have hV (x : Site) : Moderate ν.toMeasure (Compact.moved b₀ B₀ m) (V x) := hb₀.moderate hU x
  have hc (x : Site) : Measurable (c x) := (hK.conductance (x, k)).ennreal_ofReal
  have hf (x : Site) : AEMeasurable (f x) ν.toMeasure :=
    hK.aemeasurable_rise (fun x => (hU x).measurable.aemeasurable) (x, k)
  have hcw (x : Site) : AEMeasurable (fun σ => c x σ * ‖w x σ‖ₑ ^ (2:ℝ)) ν.toMeasure :=
    (hc x).aemeasurable.mul ((hw x).measurable.aemeasurable.eNorm.pow_const _)
  have h4 (x : Site) (σ : SpinConfiguration N) : c x σ *
      (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ * ‖w x σ‖ₑ) =
        f x σ ^ (1/2 : ℝ) * (c x σ * ‖w x σ‖ₑ ^ (2:ℝ)) ^ (1/2 : ℝ) := by
    have h5 : f x σ = c x σ *
        ‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ ^ (2:ℝ) := by
      simp only [f, rise, c]
      rw [ENNReal.ofReal_mul (Compact.conductance_mem hβ.le _ σ).1, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    rw [h5, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.rpow_one]
    calc _ = c x σ ^ (1/2 + 1/2 : ℝ) *
          (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ * ‖w x σ‖ₑ) := by
          rw [add_halves, ENNReal.rpow_one]
      _ = _ := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          ring
  have h5 : ∑ x ∈ S, ∫⁻ σ, f x σ ∂ν.toMeasure ≤ C₁ * R := by
    rw [← lintegral_finsetSum' _ fun x _ => hf x]
    refine (lintegral_mono fun σ => ?_).trans (h1 R hR Q g hg)
    have h6 := Finset.sum_map S (⟨fun x => (x, k), fun x y h => (Prod.ext_iff.mp h).1⟩ :
      Site ↪ LatticeBond) fun e => rise (conductance β E) (fun x => bulk β E R Q g x σ) e σ
    exact h6.symm.le.trans (sum_le_tsum _)
  have h6 : ∑ x ∈ S, ∫⁻ σ, c x σ * ‖w x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure ≤
      (l:ℝ≥0∞) ^ 3 * (κ * (2 * (C₂ + C₃)) * dense R l) := by
    have a1 := h2 R hR Q g hg l hl (fun _ _ => 1) fun _ => moderate_one
    have a2 := h3 R hR Q g hg l hl (fun _ _ => 1) (fun _ => moderate_one) (fun x => (x, k))
      fun x => bond_near x k
    simp only [eNorm_one, one_mul] at a1 a2
    have a3 (x : Site) : ∫⁻ σ, c x σ * ‖w x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure ≤ κ * (2 *
        (∫⁻ σ, ‖V x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure + ∫⁻ σ, ‖w x σ - V x σ‖ₑ ^ (2:ℝ) ∂ν.toMeasure)) := by
      rw [← lintegral_add_left' ((hV x).measurable.aemeasurable.eNorm.pow_const _),
        ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun σ => mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Compact.conductance_mem hβ.le _ σ).2) (enorm_sq_le _ _)
    refine (Finset.sum_le_sum fun x _ => a3 x).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add a1 (a2.trans (mul_le_mul_right
      (mul_le_mul_right (sparse_le_dense hR hl) _) _))) _) _).trans (le_of_eq ?_)
    ring
  simp only [show ∀ x σ, ENNReal.ofReal (conductance β E (x, k) σ) *
    (‖bulk β E R Q g (target (x, k)) σ - bulk β E R Q g x σ‖ₑ *
      ‖posted β E n R Q g (x, k) σ‖ₑ) = _ from h4]
  refine (sum_lintegral_split _ (fun x _ => hf x) (fun x _ => hcw x) (by norm_num) (by norm_num)
    (by norm_num)).trans ((mul_le_mul' (ENNReal.rpow_le_rpow h5 (by norm_num))
      (ENNReal.rpow_le_rpow h6 (by norm_num))).trans (le_of_eq ?_))
  rw [mul_left_comm _ (κ * (2 * (C₂ + C₃))), ENNReal.mul_rpow_of_nonneg C₁ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg (κ * (2 * (C₂ + C₃))) _ (by norm_num)]
  ring

end

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
