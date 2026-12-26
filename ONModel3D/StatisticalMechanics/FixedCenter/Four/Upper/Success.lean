module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Failed
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Mass

/-! Consequences of a successful upper test on a retained pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.retained_le (i j : I) (hk : b.Retained i j) :
    d.K i j ≤ 16 * b.width i := by
  refine hk.trans ?_
  have h₁ : b.width j ≤ 2 := b.upper _ (b.mem j)
  linarith only [mul_le_mul_of_nonneg_left h₁ (b.width_pos q i).le]

theorem Bins.joint_high (i j : I) (hj : z ^ 3 ≤ d.x j)
    (hk : b.Retained i j) (hh : b.High i j) :
    joint d t L i j ≤ L * d.x j * (d.x i + 20 * b.width i) := by
  have hy := q.basic.x_nonneg j
  have hw := (b.width_pos q i).le
  have h₁ := mul_le_mul (q.tiny.trans hj) (b.retained_le q i j hk)
    (q.basic.K_nonneg i j) hy
  have h₂ := le_mul_of_one_le_left (mul_nonneg hy hw) q.one
  unfold Bins.High at hh
  unfold joint
  linarith only [hh, h₁, h₂]

theorem Bins.joint_high_typical (i j : I) (hi : b.Typical i) (hj : z ^ 3 ≤ d.x j)
    (hk : b.Retained i j) (hh : b.High i j) :
    joint d t L i j ≤ 22 * L * M * d.x j := by
  have h₁ := b.joint_high q i j hj hk hh
  have h₂ : d.x i + 20 * b.width i ≤ 22 * M := by
    linarith only [hi.2.1, b.width_typical q i hi]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂
    (mul_nonneg q.Lpos.le (q.basic.x_nonneg j))).trans_eq (by ring))

theorem Bins.joint_typical (i j : I) (hi : b.Typical i) :
    joint d t L i j ≤ 6 * M * d.K i j := by
  refine (q.joint_le i j (q.zsmall.trans hi.1)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hi.2.1]) (q.basic.K_nonneg i j)

theorem Bins.retained_typical (i j : I) (hi : b.Typical i) (hk : b.Retained i j) :
    d.K i j ≤ 8 * M * b.width j := by
  refine hk.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.width_typical q i hi) (by norm_num)) (b.width_pos q j).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
