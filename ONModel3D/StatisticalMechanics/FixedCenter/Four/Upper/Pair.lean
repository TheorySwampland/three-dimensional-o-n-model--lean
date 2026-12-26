module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Fault
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Tiny

/-! A pointwise majorant by an exhaustive split across the endpoint and spectral tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.majorant (g : I → I → ℝ) (a : I → ℝ) (z t σ : ℝ) (i j : I) : ℝ :=
  tinyCost d M z t L i j + b.fault z i j + b.failed z i j +
    (b.row z t i j + b.col i j) + b.regular g a t σ i j

variable (q : Control d u h M z t L) {σ U V : ℝ} {g : I → I → ℝ} {a : I → ℝ}
include q

theorem Bins.regular_total (hs : 0 < σ) (hu : (∑ i, ∑ j, g i j ^ 2) ≤ U)
    (hv : (∑ i, a i ^ 2) ≤ V) :
    total h (b.regular g a t σ) ≤
      1152 * (h * M * U + M ^ 2 / σ * V + σ * ∑ i, d.A i) := by
  have hm := q.Mpos
  have hh := q.hpos
  have ha := Finset.sum_nonneg (s := Finset.univ) fun i _ => q.basic.A_nonneg i
  have hV := (Finset.sum_nonneg fun i _ => sq_nonneg (a i)).trans hv
  unfold Bins.regular
  rw [total_add, total_mul, total_mul h (48 / σ)]
  have hg : total h (fun i j => g i j ^ 2) ≤ h * U :=
    mul_le_mul_of_nonneg_left hu hh.le
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1152 * M))
    (mul_le_mul_of_nonneg_left (b.residual_total q hv)
      (by positivity : 0 ≤ 48 / σ))).trans ?_
  field_simp
  linarith only [mul_nonneg (sq_nonneg M) hV, mul_nonneg (sq_nonneg σ) ha]

theorem Bins.pair (hs : 0 < σ) (i j : I) (hg : d.K i j ≤ g i j + a i + a j) :
    M * charge d t L i j ≤ b.majorant g a z t σ i j := by
  have ht := q.tinyCost_nonneg i j
  have hf := b.fault_nonneg q i j
  have hl := b.failed_nonneg q i j
  have hr := b.row_nonneg q i j
  have hc := b.col_nonneg q i j
  have hp := b.regular_nonneg q g a hs i j
  unfold Bins.majorant
  by_cases ht' : d.x i < z ∨ d.x j < z ^ 3
  · exact (q.pay_tiny i j ht').trans (by linarith only [hf, hl, hr, hc, hp])
  have hx := le_of_not_gt fun he => ht' (Or.inl he)
  have hy := le_of_not_gt fun he => ht' (Or.inr he)
  by_cases hk : b.Retained i j
  · have h₁ (he : b.width i ≤ b.loss i j) :=
      b.pay_failed q i j hx hy hk he
    by_cases hh : b.High i j
    · by_cases hi : b.Typical i
      · by_cases hj : b.Typical j
        · exact (b.pay_regular q hs i j hi hj hk hg).trans (by linarith only [ht, hf, hl, hr, hc])
        by_cases he : Low d M i j
        · exact (b.pay_col q i j hi hj hy hk hh he).trans (by linarith only [ht, hf, hl, hr, hp])
        exact (h₁ (b.low_loss q i j hi he)).trans (by linarith only [ht, hf, hr, hc, hp])
      exact (b.pay_row q i j hx hy hi hk hh).trans (by linarith only [ht, hf, hl, hc, hp])
    exact (h₁ (b.high_loss q i j hh)).trans (by linarith only [ht, hf, hr, hc, hp])
  exact (b.pay_fault q i j hx hk).trans (by linarith only [ht, hl, hr, hc, hp])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
