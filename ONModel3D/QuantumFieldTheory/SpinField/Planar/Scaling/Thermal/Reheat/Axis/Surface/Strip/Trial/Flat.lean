module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Trial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At fixed temperature choose a long closing period before refining the angular grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat

open Matrix Filter
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Flat (full full_pos extend ratios)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

variable (β : Length.Band)

/-- At fixed spatial periods, the normalized second moment of the transfer
matrix stays bounded as the angular grid is refined. -/
theorem trace_square_ratio_bounded (b d : ℕ+) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ((layer β n b d) ^ 2).trace.re / ‖layer β n b d‖ ^ 2 ≤ C := by
  let a := Real.exp (area β b d - 1)
  let M := full (β : ℝ) 2 b d + 1
  have ha : 0 < a := Real.exp_pos _
  have hM : 0 ≤ M := (add_pos (full_pos (β : ℝ) 2 b d) zero_lt_one).le
  refine ⟨M / a ^ 2, div_nonneg hM (sq_nonneg a), ?_⟩
  filter_upwards [log_norm_lower β b d (by norm_num : (0 : ℝ) < 1),
    (Z_tendsto β 2 b d).eventually (ge_mem_nhds (lt_add_one (full (β : ℝ) 2 b d)))]
    with n hn hZ
  have ha' : a ≤ ‖layer β n b d‖ := by
    simpa only [a, Real.exp_log (layer_norm_pos β n b d)] using Real.exp_le_exp.mpr hn
  change Z β n 2 b d ≤ M at hZ
  have htr : ((layer β n b d) ^ 2).trace.re = Z β n 2 b d := trace_re β n 2 b d
  rw [htr]
  calc
    Z β n 2 b d / ‖layer β n b d‖ ^ 2 ≤ M / ‖layer β n b d‖ ^ 2 :=
      div_le_div_of_nonneg_right hZ (sq_nonneg _)
    _ ≤ M / a ^ 2 :=
      div_le_div_of_nonneg_left hM (pow_pos ha _) (pow_le_pow_left₀ ha.le ha' 2)

/-- For fixed spatial periods and a fixed extension, the initial time period
can be chosen before refining the angular grid. -/
theorem trace_tail (b d : ℕ+) (D : ℕ) (k : ℕ+) :
    ∃ q : ℕ+, k ≤ q ∧ 2 ≤ q.val ∧ ∀ᶠ n in atTop,
      ‖layer β n b d‖ ^ D * Z β n q b d ≤
        (1 + 1 / (k.val : ℝ)) * Z β n ⟨q.val + D, Nat.add_pos_left q.pos D⟩ b d := by
  obtain ⟨C, hC₀, hC⟩ := trace_square_ratio_bounded β b d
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
         (((layer β n b d) ^ 2).trace.re / ‖layer β n b d‖ ^ 2) ≤ 1 / (k.val : ℝ) := by
    calc
      _ ≤ (D : ℝ) / ((q.val : ℝ) - 1) * C :=
        mul_le_mul_of_nonneg_left hn (div_nonneg (Nat.cast_nonneg _) hqr.le)
      _ = (D : ℝ) * C / ((q.val : ℝ) - 1) := div_mul_eq_mul_div₀ _ _ _
      _ ≤ _ := (div_le_div_iff₀ hqr hkr).2 (by simpa only [one_mul] using hden)
  have h := Spectrum.trace_tail (layer_pos β n b d) (norm_pos_iff.mp (layer_norm_pos β n b d)) hq₂ D
  have hR : ((layer β n b d) ^ (q.val + D)).trace.re = Z β n R b d := trace_re β n R b d
  rw [trace_re β n q b d, hR, mul_div_assoc] at h
  exact h.trans (by
    rw [mul_comm (Z β n R b d)]
    exact mul_le_mul_of_nonneg_right (add_le_add_right hsmall 1) (Z_pos β n R b d).le)

variable {n : ℕ} {b d : ℕ+}

/-- Normalized reading of a matrix on one cut of the periodic cylinder. -/
def close (q : ℕ+) (U : Matrix (Layer n b d) (Layer n b d) ℂ) : ℂ :=
  (U * layer β n b d ^ q.val).trace / (Z β n q b d : ℂ)

/-- The matrix between the two tests accounts for D transfer steps. -/
def trial (q : ℕ+) (D : ℕ) (U M V : Matrix (Layer n b d) (Layer n b d) ℂ) : ℂ :=
  (Uᴴ * M * V * layer β n b d ^ q.val).trace / (Z β n (extend q D) b d : ℂ)

theorem trial_bound (q : ℕ+) (D : ℕ)
    (U M V : Matrix (Layer n b d) (Layer n b d) ℂ)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hM : ‖M‖ ≤ ‖layer β n b d‖ ^ D * δ)
    (hZ : ‖layer β n b d‖ ^ D * Z β n q b d ≤ (1+ε) * Z β n (extend q D) b d) :
    ‖trial β q D U M V‖^2 ≤ ((1+ε)*δ)^2 * (‖close β q (Uᴴ*U)‖ * ‖close β q (Vᴴ*V)‖) := by
  let A := layer β n b d ^ q.val
  have hU := Z_pos β n q b d
  have hV := Z_pos β n (extend q D) b d
  have h := thermal_cauchy U M V ((layer_pos β n b d).pow q.val)
  have h' : (Uᴴ * U * A).trace.re * (Vᴴ * V * A).trace.re ≤
      ‖(Uᴴ * U * A).trace‖ * ‖(Vᴴ * V * A).trace‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (norm_nonneg _)
  have hg := h.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg _))
  have hr : ‖M‖ * Z β n q b d / Z β n (extend q D) b d ≤ (1+ε)*δ := by
    rw [div_le_iff₀ hV]
    refine (mul_le_mul_of_nonneg_right hM hU.le).trans ?_
    rw [mul_right_comm,mul_right_comm (1+ε)]
    exact mul_le_mul_of_nonneg_right hZ hδ
  simp only [trial,close,norm_div,Complex.norm_real,Real.norm_of_nonneg hU.le,
    Real.norm_of_nonneg hV.le,div_pow]
  refine (div_le_div_of_nonneg_right hg (sq_nonneg _)).trans ?_
  rw [ratios hU hV]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
end
