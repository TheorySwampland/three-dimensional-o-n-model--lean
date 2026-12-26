module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Power

/-! The fourth-power tail for the second signal gives the exponent 2/3
in the first three visits and a cost proportional to the inverse square
threshold in the common visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

variable {u a M h : ℝ} {r s : Row} {z : ℝ}

namespace Band

variable (g : Band u a M h)
include g

theorem tail (hz : 8.005 ≤ a + r.e - 0.0004 - 2*z) :
    u ^ a * (r.error u ^ 2 / (u ^ z)^2) ≤ amount u := by
  rw [Row.error, g.toTiny.square, g.toTiny.square, ← Real.rpow_sub g.pos,
    ← Real.rpow_add g.pos]
  exact g.toTiny.pay (by linarith only [hz])

theorem normal (hf : 8.005 ≤ 2*a + (r.e/2 - 0.0002))
    (hs : 8.005 ≤ a + 2*r.e/3 - 0.0004) :
    M * ((M + u^(r.e/6)) * r.error u + 2 * (r.error u ^ 2 / (u^(r.e/6))^2)) ≤
      5 * amount u := by
  have hu := g.pos
  have he : 0 < r.error u := Real.rpow_pos_of_pos hu _
  have h₁ := g.toTiny.pay hf
  rw [Real.rpow_add hu, ← g.toTiny.square] at h₁
  have h₂ : u ^ a * (u^(r.e/6) * r.error u) ≤ amount u := by
    rw [Row.error, ← Real.rpow_add hu, ← Real.rpow_add hu]
    exact g.toTiny.pay (by linarith only [hs])
  have h₃ := g.tail (r := r) (z := r.e/6) (by linarith only [hs])
  have hM := g.mpos
  calc
    _ ≤ u ^ a * ((u ^ a + u^(r.e/6)) * r.error u + 2 * (r.error u ^ 2 / (u^(r.e/6))^2)) := by
      gcongr <;> exact g.high
    _ ≤ _ := by
      change (u ^ a)^2 * r.error u ≤ amount u at h₁
      linarith only [h₁, h₂, h₃, g.toTiny.pos_amount]

theorem tower (hm : 8.005 ≤ a + s.D + s.L + z) (hd : 8.005 ≤ a + r.e - 0.0004 - 2*z) :
    M * (u^z * (s.cut u * s.freq u) + 2 * (r.error u ^ 2 / (u^z)^2)) ≤
      5 * amount u := by
  have hu := g.pos
  have h₁ : u^a * (u^z * (s.cut u * s.freq u)) ≤ amount u := by
    simp only [Row.cut, Row.freq, ← Real.rpow_add hu]
    exact g.toTiny.pay (by linarith only [hm])
  have hp : 0 ≤ u^z * (s.cut u * s.freq u) + 2 * (r.error u ^ 2 / (u^z)^2) := by
    unfold Row.cut Row.freq
    positivity
  refine (mul_le_mul_of_nonneg_right g.high hp).trans ?_
  linarith only [h₁, g.tail hd, g.toTiny.pos_amount]

theorem terminal (he : 8.005 ≤ a + r.D + r.L) :
    M * (r.cut u * r.freq u) ≤ amount u := by
  have hu := g.pos
  unfold Row.cut Row.freq
  refine (mul_le_mul_of_nonneg_right g.high (by positivity)).trans ?_
  rw [← Real.rpow_add hu, ← Real.rpow_add hu]
  exact g.toTiny.pay (by linarith only [he])

end Band

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
