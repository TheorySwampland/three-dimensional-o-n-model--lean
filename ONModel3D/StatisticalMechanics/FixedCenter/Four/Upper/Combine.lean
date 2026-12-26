module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Budget
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Sampling

/-! The sampled expense is bounded by the common linear budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


theorem Geometry.combine {u M z t L D R P X Y B C : ℝ} (g : Geometry u M z t L)
    (hp : 0 ≤ P) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 ≤ C) (hb : X ≤ B)
    (hd : D ≤ 36 * L ^ 3 * (P + X + Y)) (hr : R ≤ 4 * L ^ 2 * (L ^ 30 * B + M * C)) :
    D + R ≤ L ^ 80 * (P + (Y + C) + B) := by
  have hB := hx.trans hb
  have hl := g.Lpos
  have h₁ : D ≤ 36 * L ^ 3 * (P + (Y + C) + B) :=
    hd.trans (mul_le_mul_of_nonneg_left (by linarith only [hc, hb]) (by positivity))
  have h₂ : R ≤ 4 * L ^ 2 * (L ^ 30 * (P + (Y + C) + B)) := by
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h₀ : M * C ≤ L ^ 30 * (P + (Y + C)) :=
      (mul_le_of_le_one_left hc g.Mle).trans ((by linarith only [hp, hy] : C ≤ P + (Y + C)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ g.one)))
    linarith only [h₀]
  have h₃ : 36 * L ^ 3 + 4 * L ^ 32 ≤ L ^ 80 := by
    calc
      _ ≤ 40 * L ^ 32 := by linarith only [pow_le_pow_right₀ g.one (by decide : 3 ≤ 32)]
      _ ≤ L * L ^ 32 := mul_le_mul_of_nonneg_right (by linarith only [g.large]) (by positivity)
      _ ≤ L ^ 80 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ g.one (by decide)
  refine (add_le_add h₁ h₂).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (by positivity))
  exact le_of_eq (by ring)

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.sampled :
    M * total h d.R ≤ 4 * L ^ 2 * (total h (fun i j => M * charge d t L i j) +
      M * total h (fun i j => d.K i j * d.δ i j)) := by
  have h₁ := total_mono q.hpos.le q.pair_le
  rw [total_mul, total_add] at h₁
  rw [total_mul]
  exact (mul_le_mul_of_nonneg_left h₁ q.Mpos.le).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
