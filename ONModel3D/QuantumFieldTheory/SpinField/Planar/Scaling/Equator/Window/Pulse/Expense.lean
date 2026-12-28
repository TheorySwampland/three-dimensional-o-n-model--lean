module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same dyadic cost bound on the five short words and the
interior layers of the repeated word. Only a separate fixed-geometry
growth bound is needed for the replacements of binary paths. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Real UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

/-- At a fixed pulse geometry, the constant in the growth estimate
can depend on all the parameters. The other two bounds use the same
width cost G and constants independent of the step and width. -/
structure Expense (I : Path → ℝ) (G : ℝ → ℝ) (z h ε C K : ℝ) : Prop where
  dyadic : ∀ m : ℤ, G (2 * 2 ^ m) ≤ K
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ w : PulseWord, Pure w →
    |I (pulses w)| ≤ B * (1 + w.length : ℝ) * log (2 + w.length)
  short : ∀ m : ℤ, 2 * (2 : ℝ) ^ m ≤ ε * h / 16 → 2 * (2 : ℝ) ^ m ≤ 2 * √(ε / (2 - ε)) →
    Short I (C * h ^ 3 * G (2 * 2 ^ m) / (2 * 2 ^ m))
  retreat : Retreat I G h ε z C

variable {d : Path → Path → ℝ} {I : Path → ℝ} {G q : ℝ → ℝ}
  {z h ε C K H E : ℝ}

namespace Expense

theorem cap (b : Expense I G z h ε C K) (a : Motion d I q h) :
    ∃ A : ℝ, 0 ≤ A ∧ Cap I A := by
  obtain ⟨B, hB, hb⟩ := b.growth
  refine ⟨4 * B, by positivity, fun w hw => ?_⟩
  rcases w.length.eq_zero_or_pos with hn | hn
  · obtain rfl := List.length_eq_zero_iff.mp hn
    rw [show I (pulses []) = 0 from a.flat 0]
    simp
  have hpos : (1 : ℝ) ≤ w.length := by exact_mod_cast hn
  have hle : log (2 + w.length : ℝ) ≤ 1 + w.length := by
    linarith only [log_le_sub_one_of_pos (show 0 < (2 + w.length : ℝ) by positivity)]
  have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + w.length by positivity)
    (show (1 : ℝ) + w.length ≤ 2 * w.length by linarith only [hpos]) 2
  refine (hb w hw).trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hsq hB]

private theorem short_width (hh : 0 < h) (hh' : h < 1)
    (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ m : ℤ, ε * h / 32 ≤ 2 * (2 : ℝ)^m ∧ 2 * (2 : ℝ)^m ≤ ε * h / 16 ∧
      2 * (2 : ℝ)^m ≤ 2 * √(ε / (2 - ε)) := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow (show 0 < ε * h / 32 by positivity)
    (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hm'
  have hη : ε / 2 ≤ ε / (2 - ε) :=
    div_le_div_of_nonneg_left hε.le (by linarith only [hε']) (sub_le_self _ hε.le)
  have hroot : ε ≤ 2 * √(ε / (2 - ε)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt ((half_pos hε).le.trans hη)]
    nlinarith only [hη, hε, hε']
  exact ⟨m, by linarith only [hm'], by linarith only [hm],
    by linarith only [hm, hroot, hε, mul_le_of_le_one_right hε.le hh'.le]⟩

theorem short_bound (b : Expense I G z h ε C K) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hh : 0 < h) (hh' : h < 1) (hε : 0 < ε) (hε' : ε < 1 / 4) :
    Short I (32 * C * K * h ^ 2 / ε) := by
  obtain ⟨m, hm, hm', hρ⟩ := short_width hh hh' hε hε'
  have hs := b.short m hm' hρ
  have hle : C * h ^ 3 * G (2 * 2 ^ m) / (2 * 2 ^ m) ≤ 32 * C * K * h ^ 2 / ε := by
    calc
      _ ≤ C * h ^ 3 * K / (2 * 2 ^ m) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b.dyadic m) (by positivity))
          (by positivity)
      _ ≤ C * h ^ 3 * K / (ε * h / 32) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm
      _ = _ := by field_simp
  exact ⟨hs.primary.trans hle, hs.secondary.trans hle, hs.forward.trans hle,
    hs.backward.trans hle, hs.double.trans hle⟩

theorem long_bound (b : Expense I G z h ε C K) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hh : 0 < h) (hε : 0 < ε) (hε' : ε < 1 / 4) :
    Long I h ε z (32 * C * K) := by
  intro δ hδ
  obtain ⟨n, k, hn, hk, hr⟩ := b.retreat.long hh hε hε' hC hK b.dyadic δ hδ
  exact ⟨n, k, hn, hk, by linarith only [hr, show 0 ≤ C * K * √ε by positivity]⟩

end Expense

/-- Fix the common constants before constructing the table at each pair
of small positive parameters. The width cost itself can vary with the
table if its dyadic upper bound is common. -/
theorem tables_of_expense (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : ∀ h : ℝ, 0 < h → h < H → ∀ ε : ℝ, 0 < ε → ε < E →
      ∃ (d : Path → Path → ℝ) (I : Path → ℝ) (G : ℝ → ℝ),
        Motion d I q h ∧ Expense I G z h ε C K) :
    Tables q z (32 * C * K) (min H 1) (min E (1 / 4)) := by
  intro h hh hh' ε hε hε'
  obtain ⟨hH, h₁⟩ := lt_min_iff.mp hh'
  obtain ⟨hE, h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨d, I, G, a, b⟩ := hm h hh hH ε hε hE
  exact ⟨d, I, a, b.cap a, b.short_bound hC hK hh h₁ hε h₂, b.long_bound hC hK hh hε h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
