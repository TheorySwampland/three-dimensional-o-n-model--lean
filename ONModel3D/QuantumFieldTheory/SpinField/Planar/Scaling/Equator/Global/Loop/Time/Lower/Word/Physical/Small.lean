module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Short
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two orientations of a short pulse

Read at a width between one thirty-second and one sixteenth of εh.
The same rail measurement covers both orientations and all four pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Real Set
open Window.Pulse
open Window.Pulse.Rail
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open UniqueCFT.Entropy.Pulse

variable {G : ℝ → ℝ} {I : Path → ℝ} {ε h α A : ℝ}
  {a : Ledger G} {s : Speed 1 h (ε / 4) (1 - margin ε)}

private theorem short_power {x ρ : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hx : 0 < x) (hl : x/32 ≤ ρ) (hu : ρ ≤ 1) :
    ρ^α + ρ^(-α) ≤ 4 * x^(-α) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hl
  have hh : (32:ℝ)^α ≤ 2 := by
    calc
      _ = (2:ℝ)^((5:ℕ) * α) := by rw [rpow_natCast_mul zero_le_two 5]; norm_num
      _ ≤ (2:ℝ)^((1:ℝ)) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num; linarith only [ha.2])
      _ = _ := rpow_one _
  have he := rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr ha.1.le)
  rw [div_rpow hx.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 32), div_inv_eq_mul] at he
  have hf := rpow_le_rpow_of_exponent_ge hp hu (show -α ≤ α by linarith only [ha.1])
  linarith only [hf,he,mul_le_mul_of_nonneg_left hh (rpow_nonneg hx.le (-α))]

variable (f : a.Original s I) (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hh : h ∈ Ioc (0:ℝ) (1/128)) (hε : ε ∈ Ioo (0:ℝ) (1/8)) (hA : 0 ≤ A)
    (hg : ∀ j : ℤ, G (2*2^j) ≤ A * ((2*2^j)^α + (2*2^j)^(-α)))

include f ha hh hε hA hg

theorem small (w : PulseWord) (hw : Pure w) (hl : w.length ≤ 8) :
    |I (pulses w)| ≤ h*(196608*A)*(h^(1-α)*ε^(-1-α)) := by
  have hh₀ := hh.1
  have he := hε.1
  have hs : ε < 1/4 := by linarith only [hε.2]
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (show 0 < ε*h/32 by positivity)
    (by norm_num : (1:ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at hj'
  have hu : 2 * (2:ℝ)^j ≤ ε*h/16 := by linarith only [hj]
  have hd : ε*h/32 ≤ 2 * (2:ℝ)^j := by linarith only [hj']
  have hm : ε*h ≤ ε := mul_le_of_le_one_right he.le (hh.2.trans (by norm_num))
  have hρ : 2 * (2:ℝ)^j ≤ 2*√(ε/(2-ε)) := by
    have hp : ε/2 ≤ ε/(2-ε) :=
      div_le_div_of_nonneg_left he.le (by linarith) (sub_le_self _ he.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (2:ℝ) (√(ε/(2-ε))), sq_sqrt ((half_pos he).le.trans hp)]
    nlinarith only [hu,hm,hp,he,hs,show 0 < 2*(2:ℝ)^j by positivity]
  refine (Ledger.small_word (f.profiles he hs) hh₀ he hs (by norm_num : (1536:ℝ) ≤ 1536)
    w hw hl j hu hρ).trans ?_
  have hb := (hg j).trans (mul_le_mul_of_nonneg_left
    (short_power ha (by positivity) hd (by linarith only [hm,hu,hs])) hA)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq ?_
  rw [mul_rpow he.le hh₀.le, rpow_sub hh₀, rpow_sub he, rpow_one, rpow_neg_one]
  simp only [rpow_neg hh₀.le, rpow_neg he.le]
  field_simp
  ring

theorem single : ∀ p ∈ ({first,second} : Set Path),
    |I p| ≤ h*(196608*A)*(h^(1-α)*ε^(-1-α)) := by
  intro p hp
  rcases hp with rfl | rfl
  · exact small f ha hh hε hA hg period (by unfold PulseWord.Pure; decide) (by decide)
  · exact small f ha hh hε hA hg opposite (by unfold PulseWord.Pure; decide) (by decide)

theorem join : ∀ p ∈ ({first,second} : Set Path), ∀ q ∈ ({first,second} : Set Path),
    |I (p ++ q)| ≤ h*(196608*A)*(h^(1-α)*ε^(-1-α)) := by
  intro p hp q hq
  have hr (u v : PulseWord) (hw : Pure (u ++ v)) (hl : (u ++ v).length ≤ 8) :
      |I (pulses u ++ pulses v)| ≤ h*(196608*A)*(h^(1-α)*ε^(-1-α)) := by
    rw [← pulses_append]
    exact small f ha hh hε hA hg _ hw hl
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact hr period period (by unfold PulseWord.Pure; decide) (by decide)
  · exact hr period opposite (by unfold PulseWord.Pure; decide) (by decide)
  · exact hr opposite period (by unfold PulseWord.Pure; decide) (by decide)
  · exact hr opposite opposite (by unfold PulseWord.Pure; decide) (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
