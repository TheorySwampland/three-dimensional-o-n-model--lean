module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Long
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take repetitions to infinity with the period fixed, then let the
period grow along even dyadic block sizes. At fixed tolerance and pulse
geometry the final layer index grows at most linearly in the dyadic
exponent, so its contribution per unit length vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Filter Real UniqueCFT.Entropy.PulseWord
open scoped Topology

namespace Layer

theorem height_exists (D T : ℝ) : ∃ j : ℕ, D + 4 * T ^ 2 + 2 ≤ 2 * (4 : ℝ)^j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((D + 4 * T ^ 2 + 2) / 2)
    (by norm_num : (1 : ℝ) < 4)
  exact ⟨j, by linarith only [hj]⟩

def stop (D T : ℝ) := Nat.find (height_exists D T)

theorem stop_spec (D T : ℝ) : D + 4 * T ^ 2 + 2 ≤ 2 * (4 : ℝ) ^ stop D T :=
  Nat.find_spec (height_exists D T)

variable {h D ε : ℝ}

theorem stop_le (hD : 0 ≤ D) (h : ℝ) :
    ∃ j : ℕ, ∀ n : ℕ, stop D (4 * h * 2 ^ n) ≤ n + j := by
  obtain ⟨j, hj⟩ := height_exists D (4 * h)
  refine ⟨j, fun n => Nat.find_min' (height_exists _ _) ?_⟩
  have hn : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have he : ((2 : ℝ)^n)^2 = 4^n := by rw [pow_right_comm]; norm_num
  rw [pow_add, mul_pow, he]
  linarith only [mul_le_mul_of_nonneg_left hn hD, hn,
    mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ 4 ^ n by positivity)]

/-- Quantitative vanishing of the terminal layer correction on a
cofinal sequence of period sizes. -/
theorem residual (hD : 0 ≤ D) (hh : 0 < h) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((stop D (4 * h * 2 ^ n) : ℝ) + 1) /
      (4 * h * 2 ^ n * √ε)) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := stop_le hD h
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have ht := (h₁.add (h₀.const_mul ((j : ℝ) + 1))).div_const (4 * h * √ε)
  rw [mul_zero, add_zero, zero_div] at ht
  have ht' : Tendsto (fun n : ℕ => ((n : ℝ) + j + 1) / (4 * h * 2 ^ n * √ε))
      atTop (𝓝 0) := by
    refine ht.congr fun n => ?_
    simp only [pow_one, pow_zero, ← mul_div_assoc, mul_one, ← add_div, div_div]
    ring
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht'
  exact div_le_div_of_nonneg_right
    (add_le_add (by exact_mod_cast hj n) le_rfl) (by positivity)

end Layer

/-- The estimate after extending the full table. Its endpoint error is
removed at each fixed period before the period length is increased. -/
def Retreat (I : Path → ℝ) (G : ℝ → ℝ) (h ε z C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 ≤ D ∧
    ∀ n : ℕ, 0 < n → Even n → 2 ≤ 4 * h * n →
    ∀ m : ℤ, (2 : ℝ)^m ≤ √(ε / (2 - ε)) →
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, rate I h n k ≤ -z + δ +
      C * Layer.fee G ε (4 * h * n) m (Layer.stop D (4 * h * n)) + η

variable {I : Path → ℝ} {G : ℝ → ℝ} {h ε z C K : ℝ}

theorem Retreat.long (r : Retreat I G h ε z C) (hh : 0 < h)
    (hε : 0 < ε) (hsmall : ε < 1 / 4) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hG : ∀ i : ℤ, G (2 * 2 ^ i) ≤ K) :
    Long I h ε z (4 * C * K) := by
  intro δ hδ
  have hδ' : 0 < δ / 3 := by positivity
  obtain ⟨D, hD, hret⟩ := r (δ / 3) hδ'
  obtain ⟨m, hm, hm'⟩ := Layer.choose_width hε hsmall
  have ht := (Layer.residual hD hh hε).const_mul (4 * C * K)
  rw [mul_zero] at ht
  have hg := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
    (show 0 < 4 * h by positivity)
  obtain ⟨j, hj, hj', hj''⟩ := ((eventually_gt_atTop 0).and
    ((hg.eventually_ge_atTop 2).and (ht.eventually_lt_const hδ'))).exists
  let n := (2 : ℕ)^j
  have hn : 0 < n := pow_pos (by decide) _
  have he : Even n := Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) hj.ne'
  have hT : 2 ≤ 4 * h * n := by simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using hj'
  obtain ⟨k, hk, hrate⟩ :=
    ((eventually_gt_atTop 0).and (hret n hn he hT m hm (δ / 3) hδ')).exists
  refine ⟨n, k, hn, hk, ?_⟩
  have hfee := Layer.fee_le hε (show 0 < 4 * h * n by positivity) hK hG hm'
    (Layer.stop D (4 * h * n))
  have hen : (n : ℝ) = 2 ^ j := by simp [n]
  rw [← hen] at hj''
  linarith only [hrate, mul_le_mul_of_nonneg_left hfee hC, hj'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
end
