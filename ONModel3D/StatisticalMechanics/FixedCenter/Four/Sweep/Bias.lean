module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Square
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Scale
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Result

/-! The unconditional anisotropy and the local shift are small compared
to all the effective intensities used below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

theorem shift_le (p : Pressure.Window β a b k u s h) (hu : u ≤ 1 / 8)
    (hv : u ^ 10 ≤ v) : (s + h) ^ 2 ≤ Real.sqrt v := by
  have h1 : u ^ (16 : ℝ) ≤ u ^ 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge p.pos p.small (by norm_num)
  have h2 : s + h ≤ u ^ 3 := by
    linarith only [p.width_le, p.hle hu, h1, mul_le_mul_of_nonneg_right hu (pow_pos p.pos 3).le,
      pow_pos p.pos 3]
  have h3 := pow_le_pow_left₀ (add_nonneg p.plane p.hpos.le) h2 2
  have h4 : (u ^ 3) ^ 2 ≤ u ^ 5 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one p.pos.le p.small (by norm_num)
  exact (h3.trans h4).trans ((Real.le_sqrt (pow_pos p.pos 5).le
    ((pow_pos p.pos 10).le.trans hv)).mpr (by rw [← pow_mul]; exact hv))

private theorem small_bias (p : Pressure.Window β a b k u s h) (hu : u ≤ 1 / 8)
    {A : ℝ} (hA : 0 ≤ A) (he : 2 * A * u ^ (0.5 : ℝ) ≤ 1 / 2) :
    A * (s ^ (1 / 3 : ℝ) + h ^ 2) + u ^ 5 / 2 ≤ u ^ 5 := by
  have h1 : s ^ (1 / 3 : ℝ) ≤ u ^ 5 * u ^ (0.5 : ℝ) := by
    refine (Real.rpow_le_rpow p.plane p.width (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans ?_
    rw [← Real.rpow_mul p.pos.le, ← Real.rpow_natCast, ← Real.rpow_add p.pos]
    exact Real.rpow_le_rpow_of_exponent_ge p.pos p.small (by norm_num [Q])
  have h2 : h ^ 2 ≤ u ^ 5 * u ^ (0.5 : ℝ) := by
    refine (pow_le_pow_left₀ p.hpos.le (p.hle hu) 2).trans ?_
    rw [← Real.rpow_mul_natCast p.pos.le, ← Real.rpow_natCast u 5, ← Real.rpow_add p.pos]
    exact Real.rpow_le_rpow_of_exponent_ge p.pos p.small (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hA,
    mul_le_mul_of_nonneg_right he (pow_pos p.pos 5).le]

theorem eventually_bias (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      bias β a b c k s h ≤ u ^ 5 := by
  obtain ⟨A, hA, h⟩ := Anisotropy.anisotropyBound hβ hab hca hcb
  have he := (Five.Schedule.pow_zero (by norm_num : (0 : ℝ) < 0.5)).const_mul (2 * A)
  rw [mul_zero] at he
  have hu : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hu,
    he.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with u h0 hu he
  change 0 < u at h0
  filter_upwards [h _ _ (pow_pos h0 375) (by positivity : 0 < u ^ 5 / 2)] with k hh s t p
  exact (hh t ⟨p.field, p.upper⟩ s ⟨p.plane, p.sle⟩).trans (small_bias p hu.le hA.le he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
