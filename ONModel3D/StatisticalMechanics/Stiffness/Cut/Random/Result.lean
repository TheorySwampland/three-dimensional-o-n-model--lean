module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Budget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The random cut at the scale `R`: bumps of all widths up to `R ^ (1/8)` and
parameters at most `R ^ (1/4)` times their width. For large `R` the frontier lies
in the middle part of the band and the local jumps have a scale-free budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset Filter MeasureTheory
open scoped Topology

variable {J M : ℕ} {T ε : ℝ}

/-- The number of scales. -/
def level (R : ℕ) : ℕ := Nat.log 2 ⌊(R:ℝ) ^ (1/8 : ℝ)⌋₊

/-- The random set at the scale `R`. -/
def cutLaw (ε : ℝ) (R : ℕ) : Finset Site → ℝ :=
  weight (level R) (extent R) (inset ε R) ((R:ℝ) ^ (1/4 : ℝ))

theorem noise_calm_compl_le (J M : ℕ) (T : ℝ) : (noise (width (J := J) (M := M))).real (calm J M T)ᶜ ≤
    ((J + 1) * (4 * M + 1) ^ 3 : ℕ) * (2 * Real.exp (-(T / 2))) := by
  have h1 : (calm J M T)ᶜ ⊆ ⋃ a ∈ (univ : Finset (Label J M)),
      {ξ | Real.exp (T / 2) ≤ Real.exp (|ξ a| / (2 * width a))} := by
    intro ξ hξ
    have hξ : ¬∀ a, |ξ a| ≤ width a * T := hξ
    push Not at hξ
    obtain ⟨a, ha⟩ := hξ
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ a)) (Real.exp_le_exp.mpr ?_)
    have hw := width_pos a
    rw [le_div_iff₀ (by positivity)]
    linarith only [ha]
  have h2 (a : Label J M) : (noise width).real
      {ξ : Label J M → ℝ | Real.exp (T / 2) ≤ Real.exp (|ξ a| / (2 * width a))} ≤
        2 * Real.exp (-(T / 2)) := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ξ : Label J M → ℝ =>
      Real.exp_nonneg (|ξ a| / (2 * width a))) (integrable_exp_noise width_pos a) (Real.exp (T / 2))
    rw [integral_exp_noise width_pos a] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  refine (measureReal_mono h1 (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun a _ => h2 a).trans_eq ?_))
  have hc : (univ : Finset (Label J M)).card = (J + 1) * (4 * M + 1) ^ 3 := by
    have hb : (box (2 * M)).card = (4 * M + 1) ^ 3 := by
      have : box (2 * M) = cell 0 (2 * M) := by
        ext x
        rw [mem_box, mem_cell]
        simp
      rw [this, card_cell]
      ring
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hb]
  rw [hc, nsmul_eq_mul]

theorem half_le_calm (h : ((J + 1) * (4 * M + 1) ^ 3 : ℕ) * (2 * Real.exp (-(T / 2))) ≤ 1 / 2) :
    1 / 2 ≤ (noise (width (J := J) (M := M))).real (calm J M T) := by
  have := isProbabilityMeasure_noise (s := width (J := J) (M := M)) width_pos
  have h1 := noise_calm_compl_le J M T
  rw [probReal_compl_eq_one_sub (measurableSet_calm J M T)] at h1
  linarith only [h, h1]

theorem two_pow_level_le {R : ℕ} (hR : 1 ≤ R) : (2:ℝ) ^ level R ≤ (R:ℝ) ^ (1/8 : ℝ) := by
  have h1 : (1:ℝ) ≤ (R:ℝ) ^ (1/8 : ℝ) := Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
  have h2 : 2 ^ level R ≤ ⌊(R:ℝ) ^ (1/8 : ℝ)⌋₊ :=
    Nat.pow_log_le_self 2 (Nat.floor_pos.mpr h1).ne'
  refine le_trans ?_ (Nat.floor_le (by positivity))
  exact_mod_cast h2

theorem le_level {R j : ℕ} (h : (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ)) : j ≤ level R :=
  Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor (by exact_mod_cast h))

theorem inset_pos (hε : 0 < ε) {R : ℕ} (hR : 1 ≤ R) : 0 < inset ε R :=
  Nat.ceil_pos.mpr (mul_pos hε (by exact_mod_cast hR))

theorem eventually_room (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, HasRoom (level R) (inset ε R) ((R:ℝ) ^ (1/4 : ℝ)) := by
  have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/8)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (132 / ε)
  filter_upwards [h, eventually_ge_atTop 1] with R h hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith only [hR1]
  let t : ℝ := (R:ℝ) ^ (3/8 : ℝ)
  have e1 : (R:ℝ) ^ (1/8 : ℝ) * (R:ℝ) ^ (1/4 : ℝ) = t := by
    rw [← Real.rpow_add hR0]
    norm_num [t]
  have e2 : (R:ℝ) ^ (5/8 : ℝ) * t = R := by
    rw [← Real.rpow_add hR0]
    norm_num
  have h1 : (R:ℝ) ^ (1/8 : ℝ) ≤ t := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have h2 : 1 ≤ t := Real.one_le_rpow hR1 (by norm_num)
  have h3 := two_pow_level_le hR
  have h4 : (0:ℝ) ≤ (R:ℝ) ^ (1/4 : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  have h6 : 132 * t ≤ ε * R := by
    have h7 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h) (by positivity : 0 ≤ t)
    change 132 * t ≤ (R:ℝ) ^ (5/8 : ℝ) * ε * t at h7
    linarith only [h7, congrArg (ε * ·) e2]
  have h7 : ε * R ≤ inset ε R := Nat.le_ceil _
  refine ⟨h4, ?_⟩
  rw [pow_succ]
  linarith only [h1, h2, h3, h5, h6, h7, e1]

theorem extent_le {R : ℕ} (hR : 1 ≤ R) : extent R ≤ R ^ 4 := by
  refine Nat.ceil_le.mpr ?_
  push_cast
  rw [← Real.rpow_natCast (R:ℝ) 4]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by norm_num)

theorem level_lt {R : ℕ} (hR : 1 ≤ R) : level R < R := by
  have h1 := two_pow_level_le hR
  have h2 : (R:ℝ) ^ (1/8 : ℝ) ≤ R := by
    conv_rhs => rw [← Real.rpow_one (R:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by norm_num)
  have h3 : 2 ^ level R ≤ R := by exact_mod_cast h1.trans h2
  exact lt_of_lt_of_le Nat.lt_two_pow_self h3

theorem eventually_calm : ∀ᶠ R : ℕ in atTop,
    1 / 2 ≤ (noise (width (J := level R) (M := extent R))).real
      (calm (level R) (extent R) ((R:ℝ) ^ (1/4 : ℝ))) := by
  have ht : Tendsto (fun R : ℕ => (R:ℝ) ^ (1/4 : ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 52).comp ht).eventually_le_const
    (u := 1 / (500 * 2 ^ 52)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with R h hR
  refine half_le_calm ?_
  let y : ℝ := (R:ℝ) ^ (1/4 : ℝ) / 2
  change y ^ 52 * Real.exp (-y) ≤ _ at h
  have hy : (2 * y) ^ 52 = (R:ℝ) ^ 13 := by
    have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
    simp only [y]
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← Real.rpow_natCast _ 52, ← Real.rpow_mul hR0,
      ← Real.rpow_natCast (R:ℝ) 13]
    norm_num
  have hc : ((level R + 1) * (4 * extent R + 1) ^ 3 : ℕ) ≤ 125 * R ^ 13 := by
    have h1 : 4 * extent R + 1 ≤ 5 * R ^ 4 := by
      have := extent_le hR
      have := Nat.one_le_pow 4 R hR
      omega
    refine (Nat.mul_le_mul (level_lt hR) (Nat.pow_le_pow_left h1 3)).trans_eq ?_
    ring
  have hc' : (((level R + 1) * (4 * extent R + 1) ^ 3 : ℕ) : ℝ) ≤ 125 * (R:ℝ) ^ 13 := by
    exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  change 125 * (R:ℝ) ^ 13 * (2 * Real.exp (-y)) ≤ 1 / 2
  rw [← hy, mul_pow]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 250 * 2 ^ 52)
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · ring
  · norm_num

theorem isMixture_cutLaw (hε : 0 < ε) :
    ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (cutLaw ε R) := by
  filter_upwards [eventually_room hε, eventually_calm, eventually_ge_atTop 1] with R h1 h2 h3
  exact isMixture_weight (inset_pos hε h3) h2 h1

theorem hasLocalJumps_cutLaw : HasLocalJumps cutLaw := by
  refine ⟨jumpCost, jumpCost_nonneg, 11, fun ε hε => ?_⟩
  filter_upwards [eventually_room hε.1, eventually_calm, eventually_ge_atTop 1] with R h1 h2 h3
  intro W ω hW hω j hj
  have hR : (0:ℝ) < R := by exact_mod_cast h3
  have hω0 : 0 ≤ ω := (sub_nonneg.mpr (hW _ _ subset_rfl (inner_subset_outer _ _)
    subset_rfl)).trans hω
  refine (sum_jump_le h1 (inset_pos hε.1 h3) h2 hW hω
    ⟨j, Nat.lt_succ_of_le (le_level hj)⟩).trans ?_
  have h4 : ε * R ≤ inset ε R := Nat.le_ceil _
  have h5 : 0 < ε * R := mul_pos hε.1 hR
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg jumpCost_nonneg (by positivity)) hω0)
    (by positivity) (pow_le_pow_left₀ h5.le h4 2)

/-- One family of random sets has its frontier in the middle part of the band
and a scale-free budget of the local jumps of every monotone function. -/
theorem exists_cutLaw : ∃ w : ℝ → ℕ → Finset Site → ℝ,
    (∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R)) ∧
      HasLocalJumps w :=
  ⟨cutLaw, fun _ hε => isMixture_cutLaw hε.1, hasLocalJumps_cutLaw⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
