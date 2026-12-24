module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Square

/-! The effect of one source on the logarithm of the partition function
changes little in the presence of another, when the two have small
covariance along the whole square of intermediate strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

theorem log_partition_increment (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    {δ : ℝ} (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |covariance (fun σ => H σ + s * F σ + t * G σ) F G| ≤ δ) :
    Real.log (partition fun σ => H σ + F σ + G σ) - Real.log (partition H) ≤
      (Real.log (partition fun σ => H σ + F σ) - Real.log (partition H)) +
        (Real.log (partition fun σ => H σ + G σ) - Real.log (partition H) + δ) := by
  have hg : Continuous fun σ => H σ + G σ := hH.add hG
  let D (s : ℝ) := Real.log (partition fun σ => H σ + G σ + s * F σ) -
    Real.log (partition fun σ => H σ + s * F σ)
  have hd (s : ℝ) : HasDerivAt D (mean (fun σ => H σ + G σ + s * F σ) F -
      mean (fun σ => H σ + s * F σ) F) s :=
    (log_partition_deriv hg hF s).sub (log_partition_deriv hH hF s)
  have hb (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : ‖mean (fun σ => H σ + G σ + s * F σ) F -
      mean (fun σ => H σ + s * F σ) F‖ ≤ δ := by
    have hs' : Continuous fun σ => H σ + s * F σ := hH.add (continuous_const.mul hF)
    have h1 := mean_change_le (t := 1) (δ := δ) hs' hG hF zero_le_one
      fun t ht => by rw [covariance_comm]; exact h s hs t ht
    rw [mul_one] at h1
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) h1
    refine congrArg (fun W => |mean W F - mean (fun σ => H σ + s * F σ) F|) (funext fun σ => ?_)
    simp only [one_mul]
    ring
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0:ℝ) 1) (C := δ)
    (f := D) (x := 0) (y := 1) (fun s _ => (hd s).hasDerivWithinAt) hb (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : D 0 = Real.log (partition fun σ => H σ + G σ) - Real.log (partition H) := by
    simp only [D, zero_mul, add_zero]
  have h1 : D 1 = Real.log (partition fun σ => H σ + F σ + G σ) -
      Real.log (partition fun σ => H σ + F σ) := by
    simp only [D, one_mul, add_right_comm]
  rw [h0, h1, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hm
  linarith only [(abs_le.mp hm).2]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
