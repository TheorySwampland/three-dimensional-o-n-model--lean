module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Input

/-! Scale separation and the linear majorant to be averaged over the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper

structure Geometry (u M z t L : ℝ) : Prop where
  Mpos : 0 < M
  Mle : M ≤ 1
  zpos : 0 < z
  zsmall : z ≤ M / 2
  tpos : 0 < t
  tiny : t * L ≤ z ^ 3
  ule : u ^ 10 ≤ z ^ 3
  large : 1024 ≤ L

variable {u M z t L : ℝ} (g : Geometry u M z t L)
include g

theorem Geometry.one : 1 ≤ L := by linarith only [g.large]

theorem Geometry.Lpos : 0 < L := zero_lt_one.trans_le g.one

theorem Geometry.zle : z ≤ 1 := by linarith only [g.zsmall, g.Mle]

theorem Geometry.cube : z ^ 3 ≤ z := pow_le_of_le_one g.zpos.le g.zle (by decide)

theorem Geometry.tle : t ≤ z ^ 3 :=
  (le_mul_of_one_le_right g.tpos.le g.one).trans g.tiny

/-- The diagonal, rare sites, spectral residuals and regular pairs are
kept separate so the right side is linear in the available means. -/
def allowance (n h t M z σ U V E F A X δ : ℝ) : ℝ :=
  n * (t / M) + δ + (z / M + M) * X + E / M +
    h / (z ^ 2 * M ^ 3) * (n + E / M ^ 4 + M ^ 2 * F) +
    h * M * U + M ^ 2 / σ * V + σ * A

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
