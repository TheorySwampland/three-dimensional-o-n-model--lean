module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Power

/-! All three versions of the denominator penalty have the same uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

variable {u a M h : ℝ} {r : Row}

namespace Band

variable (g : Band u a M h)
include g

theorem regular (hprice : 8.005 ≤ Q - r.b + r.D - 2*r.L) :
    M * (h / r.prob u) * (2 / (r.cut u)^2 * r.freq u) ≤ 140 * amount u := by
  have hu := g.pos
  have hd := g.toTiny.pay hprice
  rw [Real.rpow_sub hu, Real.rpow_add hu, ← g.toTiny.square] at hd
  unfold Row.cut Row.freq
  refine (mul_le_mul_of_nonneg_right (g.hit r) (by positivity)).trans ?_
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd, g.toTiny.pos_amount]

theorem split (hh : 8.005 ≤ Q - r.b - 2*a)
    (hl : 8.005 ≤ Q - r.b + (r.e - 0.001 - 4*a) - 2*r.L) :
    M * (h / r.prob u) * (1 + 1 / (u^a/8)^2 + 1 / (r.cut u)^2 * r.tail u a) ≤
      140 * amount u := by
  have hu := g.pos
  have hd := g.toTiny.pay hl
  have hm := g.toTiny.pay hh
  have he := g.toTiny.pay (by linarith only [hh, g.range.1] : 8.005 ≤ Q - r.b)
  rw [Real.rpow_sub hu, Real.rpow_add hu, ← g.toTiny.square] at hd
  rw [Real.rpow_sub hu, ← g.toTiny.square] at hm
  unfold Row.cut Row.tail
  refine (mul_le_mul_of_nonneg_right (g.hit r) (by positivity)).trans ?_
  rw [div_pow, div_div_eq_mul_div]
  simp only [div_eq_mul_inv] at hd hm ⊢
  linarith only [hd, hm, he, g.toTiny.pos_amount]

theorem harmonic (hp : 8.005 ≤ Q - r.b) (hm : 8.005 ≤ Q - r.b - r.L + 2*a)
    (hd : 8.005 ≤ Q - r.b - r.L + (r.e/2 - 0.0002)) :
    M * (h / r.prob u) * (1 + (2*M^2 + 2*r.error u) / r.cut u) ≤ 140 * amount u := by
  have hu := g.pos
  have hd' := g.toTiny.pay hd
  have hm' := g.toTiny.pay hm
  rw [Real.rpow_add hu, Real.rpow_sub hu] at hd'
  rw [Real.rpow_add hu, Real.rpow_sub hu, ← g.toTiny.square] at hm'
  unfold Row.cut Row.error
  refine (mul_le_mul_of_nonneg_right (g.hit r) (by positivity)).trans ?_
  have hM := g.mpos
  calc
    _ ≤ 2 * u ^ (Q-r.b) * (1 + (2*(u^a)^2 + 2*u^(r.e/2 - 0.0002)) / u^r.L) := by
      gcongr
      exact g.high
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at hd' hm' ⊢
      linarith only [hd', hm', g.toTiny.pay hp, g.toTiny.pos_amount]

end Band

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
