module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Geometry

/-! The large magnetization window. The loss in each factor of `slack`
is one ten-thousandth of a power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Filter Set Upper Moderate
open scoped Topology

structure Numeric (u α M h : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  large : 1024 ≤ slack u
  αlo : 1 ≤ α
  αhi : α ≤ 1.6
  lower : u ^ α ≤ M
  upper : M ≤ 2 * u ^ α
  unit : M ≤ 1
  hpos : 0 < h
  product : h * M ≤ 2 * u ^ Q

def balance (u : ℝ) := u ^ (4.4 : ℝ)

def rate (u : ℝ) := u ^ (8.02 : ℝ)

theorem large : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1024 ≤ slack u :=
  (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-0.0001 : ℝ) < 0)).eventually
    (eventually_ge_atTop _)

theorem numeric {N : ℕ+} {β : ℝ} {a b : Fin N} {k : ℕ} {u s h : ℝ}
    (hu : 1024 ≤ slack u) (hu₁ : u ≤ 1 / 2) (w : Pressure.Window β a b k u s h)
    (hm : u ^ (1.6 : ℝ) ≤ level β a b k s h) :
    ∃ α, Numeric u α (level β a b k s h) h := by
  obtain ⟨α, hα, h₁, h₂⟩ := w.upper_range hm
  exact ⟨α, w.pos, w.small, hu, hα.1, hα.2, h₁, h₂, by linarith only [w.high, hu₁],
    w.hpos, w.product⟩

variable {u α M h : ℝ} (c : Numeric u α M h)
include c

theorem Numeric.Lone : 1 ≤ slack u := by linarith only [c.large]

theorem Numeric.Mpos : 0 < M := (Real.rpow_pos_of_pos c.pos α).trans_le c.lower

theorem Numeric.ppos : 0 < probability u α := Real.rpow_pos_of_pos c.pos _

theorem Numeric.zpos : 0 < cutoff u α := Real.rpow_pos_of_pos c.pos _

theorem Numeric.spos : 0 < balance u := Real.rpow_pos_of_pos c.pos _

theorem Numeric.rpos : 0 < rate u := Real.rpow_pos_of_pos c.pos _

theorem Numeric.ple : probability u α ≤ M ^ 4 := by
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_pos_of_pos c.pos α).le c.lower 4)
  rw [← Real.rpow_mul_natCast c.pos.le]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num; linarith only [c.αhi])

theorem Numeric.punit : probability u α ≤ 1 :=
  c.ple.trans (pow_le_one₀ c.Mpos.le c.unit)

theorem Numeric.sqrt : probability u α ≤ Real.sqrt (probability u α) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one c.ppos.le c.punit (by decide))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
