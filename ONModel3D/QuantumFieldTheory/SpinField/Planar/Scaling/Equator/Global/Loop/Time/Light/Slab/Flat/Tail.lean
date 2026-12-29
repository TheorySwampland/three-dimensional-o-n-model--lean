module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A time period that controls the trace tail across angular grids -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open Filter
open NonGaussian (betaChi)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

/-- At fixed spatial periods, the normalized second moment of the transfer
matrix stays bounded as the angular grid is refined. -/
theorem trace_square_ratio_bounded (b d : ℕ+) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ((layer n b d) ^ 2).trace.re / ‖layer n b d‖ ^ 2 ≤ C := by
  let a := Real.exp (area b d - 1)
  let M := full betaChi 2 b d + 1
  have ha : 0 < a := Real.exp_pos _
  have hM : 0 ≤ M := (add_pos (full_pos betaChi 2 b d) zero_lt_one).le
  refine ⟨M / a ^ 2, div_nonneg hM (sq_nonneg a), ?_⟩
  filter_upwards [log_norm_lower b d (by norm_num : (0 : ℝ) < 1),
    (Z_tendsto 2 b d).eventually (ge_mem_nhds (lt_add_one (full betaChi 2 b d)))]
    with n hn hZ
  have ha' : a ≤ ‖layer n b d‖ := by
    simpa only [a, Real.exp_log (layer_norm_pos n b d)] using Real.exp_le_exp.mpr hn
  change Z n 2 b d ≤ M at hZ
  have htr : ((layer n b d) ^ 2).trace.re = Z n 2 b d := trace_re n 2 b d
  rw [htr]
  calc
    Z n 2 b d / ‖layer n b d‖ ^ 2 ≤ M / ‖layer n b d‖ ^ 2 :=
      div_le_div_of_nonneg_right hZ (sq_nonneg _)
    _ ≤ M / a ^ 2 :=
      div_le_div_of_nonneg_left hM (pow_pos ha _) (pow_le_pow_left₀ ha.le ha' 2)

/-- For fixed spatial periods and a fixed extension, the initial time period
can be chosen before refining the angular grid. -/
theorem trace_tail (b d : ℕ+) (D : ℕ) (k : ℕ+) :
    ∃ q : ℕ+, k ≤ q ∧ 2 ≤ q.val ∧ ∀ᶠ n in atTop,
      ‖layer n b d‖ ^ D * Z n q b d ≤
        (1 + 1 / (k.val : ℝ)) * Z n ⟨q.val + D, Nat.add_pos_left q.pos D⟩ b d := by
  obtain ⟨C, hC₀, hC⟩ := trace_square_ratio_bounded b d
  obtain ⟨N, hN⟩ := exists_nat_ge ((D : ℝ) * C * (k.val : ℝ))
  let q : ℕ+ := ⟨N + k.val + 2, by omega⟩
  let R : ℕ+ := ⟨q.val + D, Nat.add_pos_left q.pos D⟩
  have hq₂ : 2 ≤ q.val := by change 2 ≤ N + k.val + 2; omega
  have hkq : k ≤ q := by change k.val ≤ N + k.val + 2; omega
  have hkr : (0 : ℝ) < k.val := by exact_mod_cast k.pos
  have hqr : (0 : ℝ) < (q.val : ℝ) - 1 := by
    have hq₂' : (2 : ℝ) ≤ q.val := by exact_mod_cast hq₂
    linarith
  have hden : (D : ℝ) * C * (k.val : ℝ) ≤ (q.val : ℝ) - 1 := by
    refine hN.trans ?_
    have hval : (q.val : ℝ) = N + (k.val : ℝ) + 2 := by simp [q, Nat.cast_add]
    rw [hval]
    linarith only [hkr]
  refine ⟨q, hkq, hq₂, ?_⟩
  filter_upwards [hC] with n hn
  have hsmall : (D : ℝ) / ((q.val : ℝ) - 1) *
         (((layer n b d) ^ 2).trace.re / ‖layer n b d‖ ^ 2) ≤ 1 / (k.val : ℝ) := by
    calc
      _ ≤ (D : ℝ) / ((q.val : ℝ) - 1) * C :=
        mul_le_mul_of_nonneg_left hn (div_nonneg (Nat.cast_nonneg _) hqr.le)
      _ = (D : ℝ) * C / ((q.val : ℝ) - 1) := div_mul_eq_mul_div₀ _ _ _
      _ ≤ _ := (div_le_div_iff₀ hqr hkr).2 (by simpa only [one_mul] using hden)
  have h := Spectrum.trace_tail (layer_pos n b d) (norm_pos_iff.mp (layer_norm_pos n b d)) hq₂ D
  have hR : ((layer n b d) ^ (q.val + D)).trace.re = Z n R b d := trace_re n R b d
  rw [trace_re n q b d, hR, mul_div_assoc] at h
  exact h.trans (by
    rw [mul_comm (Z n R b d)]
    exact mul_le_mul_of_nonneg_right (add_le_add_right hsmall 1) (Z_pos n R b d).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
