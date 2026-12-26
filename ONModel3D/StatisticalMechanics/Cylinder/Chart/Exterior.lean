module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Distance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The complement of a fixed cap is exponentially small after rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction FixedCenter.Large.Radial

variable {C b t δ ε : ℝ}

theorem width_limit : Tendsto (fun L : ℕ+ => (L.val:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

theorem sqrt_limit : Tendsto (fun L : ℕ+ => Real.sqrt L.val) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp width_limit

theorem cap_limit (N : ℕ+) (C : ℝ) (hb : 0 < b) (hd : 0 < δ) :
    Tendsto (fun L : ℕ+ => (area N * Real.sqrt L.val ^ (N.val - 1)) *
      (C * Real.exp (-b * L.val * δ ^ 2))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1 / 2 * ((N.val - 1:ℕ):ℝ)) (b * δ ^ 2) (by positivity)).comp width_limit
  have hu := h.const_mul (area N * C)
  rw [mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun L => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow,
    show -(b * δ ^ 2) * (L.val : ℝ) = -b * L.val * δ ^ 2 by ring]
  ring

variable {E : Type*} [NormedAddCommGroup E]

theorem bound_cap (hC : 0 ≤ C) (hb : 0 < b) {F : Spin N → E}
    (hf : ∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) (hd : 0 ≤ δ)
    {s : Spin N} (hs : δ ≤ dist s (north N)) :
    ‖F s‖ ≤ C * Real.exp (-b * L.val * δ ^ 2) := by
  refine (hf _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hd hs _)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Nat.cast_nonneg _))

theorem bound (hC : 0 ≤ C) (hb : 0 < b) {F : Spin N → E}
    (hf : ∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) (s : Spin N) :
    ‖F s‖ ≤ C := by
  simpa using bound_cap hC hb hf (le_refl 0) (dist_nonneg (x := s) (y := north N))

theorem Patch.exterior [NormedSpace ℝ E] (h : Patch N t) (hC : 0 ≤ C) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ F : Spin N → E,
      (∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) →
      ‖(area N * Real.sqrt L.val ^ (N.val - 1)) •
        (∫ s in (point L '' region N L t)ᶜ, F s ∂sphereLaw N)‖ < ε := by
  obtain ⟨δ, hd, hm⟩ := h.cap
  filter_upwards [(cap_limit N C hb hd).eventually_lt_const he] with L hL
  intro F hf
  have h₀ : 0 ≤ area N * Real.sqrt L.val ^ (N.val - 1) :=
    mul_nonneg area_pos.le (pow_nonneg (sqrt_pos L).le _)
  rw [norm_smul, Real.norm_of_nonneg h₀]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h₀) hL
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (C := C * Real.exp (-b * L.val * δ ^ 2)) ?_).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  intro s hs
  exact bound_cap hC hb hf hd.le (le_of_not_gt fun h' => hs (hm L (Metric.mem_ball.mpr h')))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
