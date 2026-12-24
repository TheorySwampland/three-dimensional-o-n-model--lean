module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Scale
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Discount
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A solution of the equation of the paths in a box is bounded in mean square at the
centre by its values on the retained set, its source and the rare exits from the
box, continuity/road.md section 5 and continuity/strip-tail.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open Retain (kept IsStationary)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal Classical

variable {N : ℕ+} {β t C c : ℝ} {E : Axes N} {x y : Site} {S B : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {V s : Site → SpinConfiguration N → ℝ}

theorem integrable_bounded {F : SpinConfiguration N → ℝ} (hF : Measurable F) {M : ℝ}
    (h : ∀ η, |F η| ≤ M) : Integrable F (shade E ν).toMeasure :=
  Integrable.of_bound hF.aestronglyMeasurable M (.of_forall h)

theorem ofReal_integral {F : SpinConfiguration N → ℝ} (hF : Measurable F) {M : ℝ}
    (h : ∀ η, |F η| ≤ M) (h0 : ∀ η, 0 ≤ F η) : ENNReal.ofReal (∫ η, F η ∂(shade E ν).toMeasure) =
      ∫⁻ η, ENNReal.ofReal (F η) ∂(shade E ν).toMeasure :=
  ofReal_integral_eq_lintegral_ofReal (integrable_bounded hF h) (.of_forall h0)

theorem pow_abs_le {v M : ℝ} (h : |v| ≤ M) (n : ℕ) : |v ^ n| ≤ M ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

/-- The rare exits in terms of the fourth moment. -/
theorem Walks.lost_square_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hx : x ∈ B) (hy : y ∈ B) (hyS : y ∉ S) {l : ℕ}
    (hl : (l:ℝ) ≤ dist x y) (hV : ∀ y, Measurable (V y)) {M : ℝ} (hM : ∀ y η, |V y η| ≤ M) :
    lost h.nonneg E ν hs S x y (value fun y η => clock (tick B) E B η * V y η ^ 2) ≤
      excess β B * ENNReal.ofReal (Real.sqrt (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) *
        Real.sqrt (∫ η, V y η ^ 4 ∂(shade E ν).toMeasure)) := by
  have hF : Measurable fun η => ENNReal.ofReal (V y η ^ 2) := ((hV y).pow_const 2).ennreal_ofReal
  refine le_trans ?_ ((h.lost_le hβ hi hs hb hSB hx hy hyS hl hF).trans (le_of_eq ?_))
  · refine lintegral_mono fun η => mul_le_mul_right (lintegral_mono fun z =>
      act_mono _ (fun w => ?_) z) _
    by_cases hw : w ∈ gate β E t y
    · rw [indicator_of_mem hw, indicator_of_mem hw, value, hw.1]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _)
        (clock_le_one (tick_nonneg B) E B _))
    · rw [indicator_of_notMem hw, indicator_of_notMem hw]
  · have h1 : ∫⁻ η, ENNReal.ofReal (V y η ^ 2) ^ (2:ℝ) ∂(shade E ν).toMeasure =
        ENNReal.ofReal (∫ η, V y η ^ 4 ∂(shade E ν).toMeasure) := by
      rw [ofReal_integral ((hV y).pow_const 4) (fun η => pow_abs_le (hM y η) 4)
        fun η => by positivity]
      refine lintegral_congr fun η => ?_
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
    have h2 (a : ℝ) : ENNReal.ofReal a ^ (1/2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
      rcases le_total 0 a with ha | ha
      · rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.sqrt_eq_rpow]
      · rw [ENNReal.ofReal_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos ha, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [h1, h2, h2, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- The estimate in one box, with explicit factors. -/
theorem Walks.square_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hadj : ∀ y ∈ S, adjacent y ⊆ B) (hx : x ∈ S) {l : ℕ}
    (hl : ∀ y ∈ B, y ∉ S → (l:ℝ) ≤ dist x y) (hV : ∀ y, Measurable (V y))
    (hsm : ∀ y, Measurable (s y)) {M : ℝ} (hM : ∀ y η, |V y η| ≤ M) (hsM : ∀ y η, |s y η| ≤ M)
    (hr : ∀ y ∈ S, Solves β E V s y) :
    ∫ η, speed β E x η * V x η ^ 2 ∂(shade E ν).toMeasure ≤ Real.exp (Real.pi / 2) *
      (2 * (1 + Real.exp (Real.pi / 2) * B.card * (6 * β)) *
          ∑ y ∈ B, ∫ η, (if y ∈ kept β E t η then V y η ^ 2 else 0) ∂(shade E ν).toMeasure +
        Real.exp (Real.pi / 2) * B.card *
          ∑ y ∈ S, B.card * ∫ η, speed β E y η * s y η ^ 2 ∂(shade E ν).toMeasure +
        ∑ y ∈ B \ S, (1 + Real.exp (Real.pi / 2) * B.card * (6 * β)) *
          (Real.sqrt (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) *
            Real.sqrt (∫ η, V y η ^ 4 ∂(shade E ν).toMeasure))) := by
  have hcard : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hSB hx⟩
  have hκ : 0 < tick B := inv_pos.mpr hcard
  have hκ' : (tick B)⁻¹ = B.card := inv_inv _
  let g := Real.exp (Real.pi / 2)
  have hg : 0 < g := Real.exp_pos _
  let W (y : Site) (η : SpinConfiguration N) := clock (tick B) E B η * V y η ^ 2
  let r (y : Site) (η : SpinConfiguration N) :=
    if y ∈ S then clock (tick B) E B η * ((tick B)⁻¹ * s y η ^ 2) else 0
  have hc0 (η : SpinConfiguration N) : 0 ≤ clock (tick B) E B η := (Real.exp_pos _).le
  have hc1 (η : SpinConfiguration N) := clock_le_one (tick_nonneg B) E B η
  have hW : ∀ y, Measurable (W y) := fun y => (measurable_clock _ E B).mul ((hV y).pow_const 2)
  have hrm : ∀ y, Measurable (r y) := fun y => by
    by_cases hy : y ∈ S
    · simp only [r, ite_eq_left hy]
      exact (measurable_clock _ E B).mul (((hsm y).pow_const 2).const_mul _)
    · simp only [r, ite_eq_right hy]
      exact measurable_const
  have hW0 : ∀ y η, 0 ≤ W y η := fun y η => mul_nonneg (hc0 η) (sq_nonneg _)
  have hr0 : ∀ y η, 0 ≤ r y η := fun y η => by
    simp only [r]
    split_ifs
    · exact mul_nonneg (hc0 η) (mul_nonneg (inv_nonneg.mpr hκ.le) (sq_nonneg _))
    · exact le_rfl
  have hWle : ∀ y η, W y η ≤ V y η ^ 2 := fun y η => mul_le_of_le_one_left (sq_nonneg _) (hc1 η)
  have hsp (y : Site) (η : SpinConfiguration N) := speed_nonneg h.nonneg E y η
  have hsp1 (y : Site) (η : SpinConfiguration N) := speed_le_one β E y η h.nonneg
  have hsq {v : Site → SpinConfiguration N → ℝ} (hv : ∀ y η, |v y η| ≤ M) (y : Site)
      (η : SpinConfiguration N) : |speed β E y η * v y η ^ 2| ≤ M ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hsp y η)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hsp1 y η)).trans (pow_abs_le (hv y η) 2)
  have hms {v : Site → SpinConfiguration N → ℝ} (hv : ∀ y, Measurable (v y)) (y : Site) :
      Measurable fun η => speed β E y η * v y η ^ 2 :=
    (measurable_speed h.nonneg E y).mul ((hv y).pow_const 2)
  have hmain := h.scale_le hβ hi hs hSB hadj hx (W := W) (r := r)
    (fun y hy => (hr y hy).square h.nonneg (hSB hy) hκ fun η => ite_eq_left hy) hW hrm hW0 hr0
    (fun y η => (hWle y η).trans ((le_abs_self _).trans (pow_abs_le (hM y η) 2)))
  have hstart : ENNReal.ofReal (∫ η, speed β E x η * V x η ^ 2 ∂(shade E ν).toMeasure) ≤
      ENNReal.ofReal g *
        ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure := by
    rw [ofReal_integral (hms hV x) (hsq hM x)
      fun η => mul_nonneg (hsp x η) (sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    rw [value, ← ENNReal.ofReal_mul (hsp x η), ← ENNReal.ofReal_mul hg.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (g * clock (tick B) E B η) * (speed β E x η * V x η ^ 2) :=
          le_mul_of_one_le_left (mul_nonneg (hsp x η) (sq_nonneg _)) (one_le_clock E B η)
      _ = _ := by simp only [W]; ring
  have hkeep (y : Site) : ∫⁻ η, (held β E t B).indicator (value W) (y, η) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (∫ η, (if y ∈ kept β E t η then V y η ^ 2 else 0)
        ∂(shade E ν).toMeasure) := by
    rw [ofReal_integral (Measurable.ite (hs.measurable_kept y) ((hV y).pow_const 2)
      measurable_const) (M := M ^ 2) (fun η => ?_) fun η => ?_]
    · refine lintegral_mono fun η => ?_
      by_cases hy : (y, η) ∈ held β E t B
      · rw [indicator_of_mem hy, ite_eq_left (show y ∈ kept β E t η from hy.2)]
        exact ENNReal.ofReal_le_ofReal (hWle y η)
      · rw [indicator_of_notMem hy]
        exact zero_le
    · split_ifs
      · exact pow_abs_le (hM y η) 2
      · rw [abs_zero]
        exact sq_nonneg M
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hpay : ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (speed β E y η) * ENNReal.ofReal (r y η)
      ∂(shade E ν).toMeasure ≤ ENNReal.ofReal (∑ y ∈ S, B.card *
        ∫ η, speed β E y η * s y η ^ 2 ∂(shade E ν).toMeasure) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg hcard.le (integral_nonneg fun η =>
      mul_nonneg (hsp y η) (sq_nonneg _))]
    refine (Finset.sum_subset hSB fun y _ hy => ?_).ge.trans (Finset.sum_le_sum fun y hy => ?_)
    · simp only [r, ite_eq_right hy, ENNReal.ofReal_zero, mul_zero, lintegral_zero]
    · rw [ENNReal.ofReal_mul hcard.le, ofReal_integral (hms hsm y) (hsq hsM y) fun η => mul_nonneg (hsp y η) (sq_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun η => ?_
      rw [← ENNReal.ofReal_mul (hsp y η), ← ENNReal.ofReal_mul hcard.le]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [r, ite_eq_left hy, hκ']
      calc _ = clock (tick B) E B η * (B.card * (speed β E y η * s y η ^ 2)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hcard.le (mul_nonneg (hsp y η) (sq_nonneg _)))
          (hc1 η)
  have hto : toll B = ENNReal.ofReal (g * B.card) := by
    rw [toll, ENNReal.ofReal_mul hg.le, ENNReal.ofReal_natCast]
  have hex : excess β B = ENNReal.ofReal (1 + g * B.card * (6 * β)) := by
    rw [excess, hto, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (show 0 ≤ g * B.card by positivity)]
  have hx0 : 0 ≤ 1 + g * B.card * (6 * β) := by positivity
  have hk0 (y : Site) : 0 ≤ ∫ η, (if y ∈ kept β E t η then V y η ^ 2 else 0)
      ∂(shade E ν).toMeasure := integral_nonneg fun η => by
    dsimp only
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hs0 : 0 ≤ ∑ y ∈ S, B.card * ∫ η, speed β E y η * s y η ^ 2 ∂(shade E ν).toMeasure :=
    Finset.sum_nonneg fun y _ => mul_nonneg hcard.le (integral_nonneg fun η =>
      mul_nonneg (hsp y η) (sq_nonneg _))
  have hl0 (y : Site) : 0 ≤ (1 + g * B.card * (6 * β)) *
      (Real.sqrt (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) *
        Real.sqrt (∫ η, V y η ^ 4 ∂(shade E ν).toMeasure)) := by positivity
  have hK0 := Finset.sum_nonneg fun y (_ : y ∈ B) => hk0 y
  have hL0 := Finset.sum_nonneg fun y (_ : y ∈ B \ S) => hl0 y
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hg.le (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two hx0) hK0) (mul_nonneg (by positivity) hs0)) hL0))).mp ?_
  refine hstart.trans ?_
  rw [ENNReal.ofReal_mul hg.le]
  refine mul_le_mul_right (hmain.trans ?_) _
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hx0) hK0)
      (mul_nonneg (by positivity) hs0)) hL0,
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg zero_le_two hx0) hK0)
      (mul_nonneg (by positivity) hs0),
    ENNReal.ofReal_mul (mul_nonneg zero_le_two hx0), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (show 0 ≤ g * B.card by positivity),
    ENNReal.ofReal_sum_of_nonneg fun y _ => hk0 y, ENNReal.ofReal_sum_of_nonneg fun y _ => hl0 y,
    hex, hto]
  refine add_le_add (add_le_add (mul_le_mul_right (Finset.sum_le_sum fun y _ => hkeep y) _)
    (mul_le_mul_right hpay _)) (Finset.sum_le_sum fun y hy => ?_)
  have hy' := Finset.mem_sdiff.mp hy
  rw [ENNReal.ofReal_mul hx0, ← hex]
  exact h.lost_square_le hβ hi hs hb hSB (hSB hx) hy'.1 hy'.2 (hl y hy'.1 hy'.2) hV hM

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
