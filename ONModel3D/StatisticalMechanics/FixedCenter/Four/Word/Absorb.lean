module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Young

/-! Absorption of the auxiliary payment with a uniform remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

variable {t K C D n W P Y : ℝ}

theorem settle (ht : Small t) (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00005 : ℝ))
    (hn : 0 ≤ D * t ^ 2 * n + C * t ^ 2 * n + P)
    (h : P ≤ 36 * tolerance t * W +
      48 * price t K * t ^ (-1.4992 : ℝ) * (D * t ^ 2 * n + C * t ^ 2 * n + P))
    (hy : tiltSize t * Y ≤ D * t ^ 2 * n + P) :
    Y ≤ 72 * multiplier t * W + (2 * D + C) * t ^ (0.5005 : ℝ) * n := by
  apply le_of_mul_le_mul_left _ ht.tilt_pos
  have hs := mul_le_mul_of_nonneg_right (ht.absorb hK hK') hn
  have h₀ := congrArg (fun u => (2 * D + C) * u * n) ht.normalize
  unfold tolerance at h
  linarith only [hs, h, hy, h₀]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
