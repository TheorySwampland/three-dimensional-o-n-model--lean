module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Series

/-! Continuous tests are summable and uniformly controlled by the total weighted mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {ι κ : Type} {B M : ℝ}
variable {s : Series ι} {t : Series κ} {f g : ℝ → ℝ} {ε δ : ℝ}

theorem Series.Control.hasSum (h : s.Control B M) (hf : Continuous f) :
    HasSum (fun i => s.weight i * f (s.x i)) (s.test f) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc 0 B))
  refine Summable.hasSum (Summable.of_norm_bounded (h.finite.mul_right A) fun i => ?_)
  by_cases hi : s.m i = 0
  · simp [s.weight_zero hi]
  rw [norm_mul, Real.norm_of_nonneg (h.nonneg i)]
  exact mul_le_mul_of_nonneg_left (hA _ (h.point i hi)) (h.nonneg i)

theorem Series.Control.error (h : s.Control B M) (hf : Continuous f) (hg : Continuous g)
    (hε : 0 ≤ ε) (he : ∀ x ∈ Icc 0 B, |f x - g x| ≤ ε) :
    |s.test f - s.test g| ≤ M * ε := by
  have hd := (h.hasSum hf).sub (h.hasSum hg)
  have hm := h.finite.hasSum.mul_right ε
  have hu (i) : |s.weight i * f (s.x i) - s.weight i * g (s.x i)| ≤ s.weight i * ε := by
    by_cases hi : s.m i = 0
    · simp [s.weight_zero hi]
    rw [← mul_sub, abs_mul, abs_of_nonneg (h.nonneg i)]
    exact mul_le_mul_of_nonneg_left (he _ (h.point i hi)) (h.nonneg i)
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (mul_le_mul_of_nonneg_right h.bound hε)
  · exact hasSum_le (fun i => (abs_le.mp (hu i)).1) hm.neg hd
  exact hasSum_le (fun i => (abs_le.mp (hu i)).2) hd hm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
