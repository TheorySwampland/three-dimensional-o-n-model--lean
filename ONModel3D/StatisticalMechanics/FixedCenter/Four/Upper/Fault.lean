module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Width
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Joint
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Total

/-! The square-summable spectral defect pays for pairs above the retained threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.fault (z : ℝ) (i j : I) : ℝ := 5 * L ^ 9 / (z ^ 2 * M) * b.defect i j ^ 2

variable (q : Control d u h M z t L)
include q

theorem Bins.fault_nonneg (i j : I) : 0 ≤ b.fault z i j := by
  have hm := q.Mpos
  have hl := q.Lpos
  unfold Bins.fault
  positivity

theorem Bins.defect_sq (i j : I) (he : ¬ b.Retained i j) :
    M ^ 2 * d.K i j ≤ L ^ 8 * b.defect i j ^ 2 := by
  have hm := q.Mpos
  have hl := q.Lpos
  have hk := q.basic.K_nonneg i j
  have h₁ : 8 * (b.width i * b.width j) ≤ d.K i j := (lt_of_not_ge he).le
  have h₂ : d.K i j ≤ 2 * b.defect i j := by
    unfold Bins.defect
    linarith only [h₁, le_max_left (d.K i j - 4 * (b.width i * b.width j)) 0]
  have h₃ : 8 * M ^ 2 / L ^ 8 ≤ d.K i j := by
    refine le_trans ?_ h₁
    rw [show 8 * M ^ 2 / L ^ 8 = 8 * (M / L ^ 4 * (M / L ^ 4)) by field_simp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (b.lower _ (b.mem i)) (b.lower _ (b.mem j))
        (by positivity) (b.width_pos q i).le) (by norm_num)
  rw [div_le_iff₀ (pow_pos hl 8)] at h₃
  linarith only [mul_le_mul_of_nonneg_right h₃ hk,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk h₂ 2) (pow_pos hl 8).le,
    mul_nonneg (sq_nonneg M) hk]

theorem Bins.pay_fault (i j : I) (hi : z ≤ d.x i) (he : ¬ b.Retained i j) :
    M * charge d t L i j ≤ b.fault z i j := by
  have hm := q.Mpos
  have hz := q.zpos
  have hl := q.Lpos
  refine (mul_le_mul_of_nonneg_left (q.charge_cut i j hi) hm.le).trans ?_
  unfold Bins.fault
  field_simp
  exact b.defect_sq q i j he

theorem Bins.fault_total {F : ℝ} (hf : (∑ i, ∑ j, b.defect i j ^ 2) ≤ F) :
    total h (b.fault z) ≤ 5 * L ^ 9 * (h / (z ^ 2 * M ^ 3) * (M ^ 2 * F)) := by
  have hm := q.Mpos
  have hz := q.zpos
  have hl := q.Lpos
  have hh := q.hpos
  simp only [total, Bins.fault, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ 5 * L ^ 9 / (z ^ 2 * M))) hh.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
