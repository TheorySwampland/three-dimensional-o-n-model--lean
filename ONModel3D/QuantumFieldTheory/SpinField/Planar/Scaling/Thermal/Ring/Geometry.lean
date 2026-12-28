module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The ring and its two windows in `temperature/window.md`. The
separation margins survive integer rounding at every sufficiently
large lattice length, with the two geometric parameters fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open Filter

/-- Lattice radius before rounding, in physical units. -/
def width (B K : ℕ) : ℝ := (8 * (B : ℝ) * K)⁻¹

/-- Physical scale of the inner magnetic window. -/
def inner (B K : ℕ) : ℝ := ((32 * (B : ℝ)) ^ 3)⁻¹ / K

/-- Actual lattice radius for the wired comparison. -/
def radius (B K n : ℕ) : ℕ := ⌊width B K * (n : ℝ)⌋₊

/-- Upper bound on the number of face patches in the wired estimate. -/
def patches (K : ℕ) : ℝ := 6 * ((K : ℝ) + 1) ^ 2

/-- Conditions for the eighth moments, the two unwired endpoints, and
the weakened band between the protective collars. -/
structure Fits (B K n : ℕ) : Prop where
  inner_steps : 2 ≤ ⌊inner B K * (n : ℝ)⌋₊
  outer_steps : 2 ≤ n
  radius_pos : 1 ≤ radius B K n
  inside : 2 * inner B K * n < radius B K n
  outside : (K : ℝ) * radius B K n < (n : ℝ) / 2
  near : 4 * B * inner B K < 2 * radius B K n / (n : ℝ)
  ordered : 2 * radius B K n / (n : ℝ) ≤ ((K : ℝ) - 1) * radius B K n / (n : ℝ)
  far : ((K : ℝ) - 1) * radius B K n / (n : ℝ) < 1 / (4 * B : ℝ)

variable {B K : ℕ}

theorem width_pos (hB : 8 < B) (hK : 256 ≤ K) : 0 < width B K := by
  unfold width
  positivity

theorem inner_pos (hB : 8 < B) (hK : 256 ≤ K) : 0 < inner B K := by
  unfold inner
  positivity

theorem inner_lt (hB : 8 < B) (hK : 256 ≤ K) :
    inner B K < ((32 * (B : ℝ)) ^ 3)⁻¹ := by
  exact div_lt_self (by positivity) (by exact_mod_cast (show 1 < K by omega))

/-- Rounding the ring radius preserves the two window inclusions and
the margins needed by the wall comparison. -/
theorem eventually_fits (hB : 8 < B) (hK : 256 ≤ K) : ∀ᶠ n in atTop, Fits B K n := by
  have hb : (8 : ℝ) < B := by exact_mod_cast hB
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast hK
  have ht := inner_pos hB hK
  have hh := width_pos hB hK
  have hsmall : 4 * B * inner B K < width B K := by
    unfold inner width
    field_simp
    nlinarith
  have hinside : 2 * inner B K < width B K :=
    lt_trans (mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) < 4 * B) ht) hsmall
  have hfar : (K : ℝ) * width B K < 1 / (4 * B : ℝ) := by
    unfold width
    field_simp
    norm_num
  have hout : (K : ℝ) * width B K < 1 / 2 := by
    refine hfar.trans ?_
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hr : Tendsto (fun n : ℕ => (radius B K n : ℝ) / n) atTop (nhds (width B K)) :=
    (tendsto_nat_floor_mul_div_atTop hh.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_nat_floor_mul_atTop _ ht).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2, (tendsto_nat_floor_mul_atTop _ hh).eventually (eventually_ge_atTop 1),
    hr.eventually_const_lt hinside, hr.eventually_const_lt hsmall] with n hi hn hp hi' hc
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hu : (radius B K n : ℝ) / n ≤ width B K :=
    (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  have ho := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)
  refine ⟨hi, hn, hp, (lt_div_iff₀ hn').mp hi', ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc] at ho
    exact ((div_lt_iff₀ hn').mp (ho.trans_lt hout)).trans_eq (by ring)
  · rw [mul_div_assoc]
    exact hc.trans_le (le_mul_of_one_le_left (by positivity) one_le_two)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hn'.le
  · rw [mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (div_nonneg (Nat.cast_nonneg _) hn'.le)) (ho.trans_lt hfar)

/-- A bounded interval of doses lies in the admissible temperature band
once its largest dose does. The comparison is simultaneous in the dose. -/
theorem eventually_band {β : ℝ} {T : ℕ → ℝ} {u : ℕ → ℕ} (hβ : 0 < β)
    (hT : Tendsto (fun i => T (u i)) atTop atTop) (Q : ℝ) :
    ∀ᶠ i in atTop, ∀ q ∈ Set.Icc 0 Q,
      β / 2 ≤ temperature β T (u i) Q ∧
      temperature β T (u i) Q ≤ temperature β T (u i) q ∧
      temperature β T (u i) q ≤ β := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (hT.const_div_atTop Q).eventually_lt_const (half_pos hβ)] with i hi hi'
  intro q hq
  unfold temperature
  exact ⟨by linarith, sub_le_sub_left (div_le_div_of_nonneg_right hq.2 hi.le) _,
    sub_le_self _ (div_nonneg hq.1 hi.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
