module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A bounded function on a half-line vanishes at infinity if every step of a
fixed length gains the factor `1 + c / s`, since these factors have a
divergent product. The errors only have to be summable,
uniform-phase-diagram/ordering/stiffness.md, section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter
open scoped Topology

variable {G : ℝ → ℝ} {K c C B s₀ : ℝ}


/-- One step for the function multiplied by a small power. -/
private theorem power_step (hc : 0 < c) (hB : 0 < B) (hC : 0 ≤ C) {s : ℝ} (hs : 1 ≤ s)
    (h0 : 0 ≤ G (s + B)) (h : (1 + c / s) * G (s + B) ≤ G s + C * Real.exp (-(2 * s))) :
    (s + B) ^ min 1 (c / B) * G (s + B) ≤ s ^ min 1 (c / B) * G s + C * Real.exp (-s) := by
  set θ := min 1 (c / B) with hθ
  have hs0 : 0 < s := one_pos.trans_le hs
  have h1 : 0 ≤ θ := le_min zero_le_one (div_nonneg hc.le hB.le)
  have h2 : θ ≤ 1 := min_le_left _ _
  have h3 : θ * B ≤ c := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le).trans_eq
    (div_mul_cancel₀ c hB.ne')
  have h4 : (s + B) ^ θ ≤ s ^ θ * (1 + c / s) := by
    have h5 := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ B / s from (neg_nonpos.mpr zero_le_one).trans (div_nonneg hB.le hs0.le)) h1 h2
    rw [show s + B = s * (1 + B / s) by field_simp, Real.mul_rpow hs0.le (by positivity)]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) (Real.rpow_nonneg hs0.le _)
    rw [← mul_div_assoc]
    exact add_le_add_right (div_le_div_of_nonneg_right h3 hs0.le) _
  have h6 : s ^ θ ≤ Real.exp s := by
    refine (Real.rpow_le_rpow_of_exponent_le hs h2).trans ?_
    rw [Real.rpow_one]
    linarith only [Real.add_one_le_exp s]
  calc
    (s + B) ^ θ * G (s + B) ≤ s ^ θ * (1 + c / s) * G (s + B) := mul_le_mul_of_nonneg_right h4 h0
    _ = s ^ θ * ((1 + c / s) * G (s + B)) := by ring
    _ ≤ s ^ θ * (G s + C * Real.exp (-(2 * s))) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs0.le _)
    _ = s ^ θ * G s + C * (s ^ θ * Real.exp (-(2 * s))) := by ring
    _ ≤ s ^ θ * G s + C * (Real.exp s * Real.exp (-(2 * s))) := by gcongr
    _ = s ^ θ * G s + C * Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 3
      ring

/-- The gains accumulate to a divergent product. -/
theorem tendsto_of_step (hc : 0 < c) (hB : 0 < B) (hC : 0 ≤ C) (h0 : ∀ s, s₀ ≤ s → 0 ≤ G s)
    (hK : ∀ s, s₀ ≤ s → G s ≤ K)
    (h : ∀ s, s₀ ≤ s → (1 + c / s) * G (s + B) ≤ G s + C * Real.exp (-(2 * s))) :
    Tendsto G atTop (𝓝 0) := by
  set θ := min 1 (c / B) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos hc hB)
  let a := max s₀ 1
  have ha : s₀ ≤ a := le_max_left _ _
  have ha1 : 1 ≤ a := le_max_right _ _
  let q := Real.exp (-B)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hB)
  have hK0 : 0 ≤ K := (h0 _ ha).trans (hK _ ha)
  have hn (r : ℝ) (hr : a ≤ r) (n : ℕ) : (r + n * B) ^ θ * G (r + n * B) ≤
      r ^ θ * G r + C * ∑ m ∈ Finset.range n, q ^ m := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : a ≤ r + n * B := hr.trans (le_add_of_nonneg_right (by positivity))
      have h1 := power_step hc hB hC (ha1.trans hs)
        (h0 _ (ha.trans (hs.trans (le_add_of_nonneg_right hB.le)))) (h _ (ha.trans hs))
      have h2 : Real.exp (-(r + n * B)) ≤ q ^ n := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by linarith only [hr, ha1])
      rw [show r + (n + 1 : ℕ) * B = r + n * B + B by push_cast; ring, Finset.sum_range_succ,
        mul_add, ← add_assoc]
      exact h1.trans (add_le_add ih (mul_le_mul_of_nonneg_left h2 hC))
  let D := (a + B) ^ θ * K + C * (1 - q)⁻¹
  have hb (s : ℝ) (hs : a ≤ s) : G s ≤ D * s ^ (-θ) := by
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, a ≤ s - n * B ∧ s - n * B ≤ a + B := by
      refine ⟨⌊(s - a) / B⌋₊, ?_, ?_⟩
      · have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hB.le)
        have h2 := (le_div_iff₀ hB).mp h1
        linarith only [h2]
      · have h1 := (Nat.lt_floor_add_one ((s - a) / B)).le
        have h2 := (div_le_iff₀ hB).mp h1
        linarith only [h2]
    have h1 := hn _ hn1 n
    rw [sub_add_cancel] at h1
    have hs0 : 0 < s := one_pos.trans_le (ha1.trans hs)
    have h2 : s ^ θ * G s ≤ D := by
      refine h1.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
        (((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun m _ => pow_nonneg hq0 m).trans_eq
          (tsum_geometric_of_lt_one hq0 hq1)) hC))
      exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans (ha1.trans hn1)) hn2 hθ0.le)
        (hK _ (ha.trans hn1)) (h0 _ (ha.trans hn1)) (by positivity)
    rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hs0 _), mul_comm]
    exact h2
  have ht : Tendsto (fun s : ℝ => D * s ^ (-θ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hθ0).const_mul D
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (eventually_atTop.mpr ⟨s₀, h0⟩) (eventually_atTop.mpr ⟨a, hb⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
