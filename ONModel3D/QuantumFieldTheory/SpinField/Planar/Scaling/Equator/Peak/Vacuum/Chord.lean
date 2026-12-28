module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Primitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lower endpoint is cut off by chord length. Elementary logarithm
bounds identify the pole and show that the remaining endpoint term
vanishes, with no change of the finite constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

private theorem log_bounds {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (h : s ^ 2 + c ^ 2 = 1) :
    c ^ 3 / s ≤ -(c / s) ^ 3 * log (c ^ 2) ∧
    -(c / s) ^ 3 * log (c ^ 2) ≤ c / s := by
  have hp := pow_pos hc 2
  have h₁ : s ^ 2 ≤ -log (c ^ 2) := by linarith only [h, log_le_sub_one_of_pos hp]
  have h₂ : -log (c ^ 2) ≤ s ^ 2 / c ^ 2 := by
    have hl := one_sub_inv_le_log_of_pos hp
    rw [show s ^ 2 = 1 - c ^ 2 by linarith only [h], sub_div, one_div,
      div_self hp.ne']
    linarith only [hl]
  have ha := mul_le_mul_of_nonneg_left h₁ (pow_pos (div_pos hc hs) 3).le
  have hb := mul_le_mul_of_nonneg_left h₂ (pow_pos (div_pos hc hs) 3).le
  rw [neg_mul, ← mul_neg]
  exact ⟨le_trans (le_of_eq (by field_simp)) ha, hb.trans_eq (by field_simp)⟩

theorem primitive_bounds {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    2 * x / 3 - 2 * sin x ≤ primitive x - 1 / sin x ∧
      primitive x - 1 / sin x ≤ 2 * x / 3 := by
  have hs := sine_pos (Ioo_subset_Ioc_self hx)
  have hc := cosine_pos hx
  obtain ⟨hl, hu⟩ := log_bounds hs hc (sin_sq_add_cos_sq x)
  have h₁ : 1 - cos x ≤ sin x ^ 2 := by
    linarith only [sin_sq_add_cos_sq x, sq_le hc.le (cos_le_one x)]
  have h₂ : 1 - cos x ^ 3 ≤ 3 * (1 - cos x) := by
    linarith only [mul_nonneg (sq_nonneg (1 - cos x)) (show 0 ≤ cos x + 2 by linarith)]
  have h₃ : 3 * (1 / sin x) - 6 * sin x ≤ cos x ^ 3 / sin x + 2 * (cos x / sin x) := by
    field_simp
    linarith only [h₁, h₂, sq_nonneg (sin x)]
  have h₄ := div_le_div_of_nonneg_right (cos_le_one x) hs.le
  unfold primitive
  constructor
  · linarith only [h₃, hl]
  · linarith only [h₄, hu]

theorem tendsto_primitive :
    Tendsto (fun x => primitive x - 1 / sin x) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => 2 * x / 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := (𝓝[>] (0 : ℝ)))).mono_right nhdsWithin_le_nhds
      |>.const_mul 2 |>.div_const 3)
  have hs : Tendsto (fun x => 2 * sin x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sin.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul 2
  have hl := hx.sub hs
  rw [sub_zero] at hl
  have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (π / 2) := Ioo_mem_nhdsGT pi_div_two_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hx
    (hb.mono fun _ h => (primitive_bounds h).1) (hb.mono fun _ h => (primitive_bounds h).2)

/-- The vacuum term with the exact chord cutoff `ε = 2 sin x`. -/
def chord (U ε : ℝ) : ℝ :=
  π / 2 * U ^ 2 * (∫ x in arcsin (ε / 2)..π / 2, kernel x) + π * U ^ 2 / ε

theorem tendsto_chord (U : ℝ) : Tendsto (chord U) (𝓝[>] 0) (𝓝 (π ^ 2 / 6 * U ^ 2)) := by
  have ht : Tendsto (fun ε : ℝ => arcsin (ε / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => arcsin (ε / 2)) :=
        continuous_arcsin.comp (continuous_id.div_const 2)
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε using arcsin_pos.mpr (half_pos hε)
  have h := ((tendsto_primitive.comp ht).const_mul (π / 2 * U ^ 2)).const_sub
    (π ^ 2 / 6 * U ^ 2)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
  have he := half_pos hε.1
  have hl : ε / 2 < 1 := by linarith only [hε.2]
  dsimp only [Function.comp_apply, chord]
  rw [integral ⟨arcsin_pos.mpr he, arcsin_lt_pi_div_two.mpr hl⟩,
    sin_arcsin (neg_one_lt_zero.trans he).le hl.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
