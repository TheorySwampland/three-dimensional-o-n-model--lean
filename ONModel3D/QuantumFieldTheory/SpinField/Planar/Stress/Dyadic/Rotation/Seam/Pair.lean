module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam

/-! # Comparing two entire charts above an arbitrary real overlap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Filter

/-- Pointwise comparison of two entire charts above a real overlap. -/
def Pair (C N R : ℝ) : Prop :=
  ∀ (x : ℝ) (F G : ℂ → ℂ), Differentiable ℂ F → Differentiable ℂ G →
    (∀ t : ℝ, |t-x| ≤ (N^121)⁻¹ → ∀ b : ℝ, |b| ≤ 4*N^16 →
      ‖F ((t:ℂ)+b*Complex.I)‖ ≤ Real.exp (C*N^17)) →
    (∀ t : ℝ, |t-x| ≤ (N^121)⁻¹ → ∀ b : ℝ, |b| ≤ 4*N^16 →
      ‖G ((t:ℂ)+b*Complex.I)‖ ≤ Real.exp (C*N^17)) →
    (∀ t : ℝ, |t-x| ≤ (N^121)⁻¹ → ‖F t - G t‖ ≤ Real.exp (-(R^(3/10:ℝ)))) →
    ∀ b : ℝ, |b| ≤ 2*N^16 → ‖F ((x:ℂ)+b*Complex.I) - G ((x:ℂ)+b*Complex.I)‖ ≤
      Real.exp (-(R^(1/5:ℝ)))

theorem pair (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, Real.exp (N^200) ≤ R → Pair C N R := by
  filter_upwards [eventually_ge_atTop (1:ℝ), seam (C+1) (by linarith)] with N hn hs
  intro R hr x F G hd he hf hg hu
  let H (z : ℂ) := F (x+z) - G (x+z)
  have ht : Differentiable ℂ (fun z : ℂ => (x:ℂ) + z) := differentiable_id.const_add _
  have hh : Differentiable ℂ H := (hd.comp ht).sub (he.comp ht)
  refine hs R hr H hh.differentiableOn ?_ ?_
  · intro z h₁ h₂
    have hx : |x+z.re-x| ≤ (N^121)⁻¹ := by rwa [add_sub_cancel_left]
    have hi : ((x+z.re : ℝ):ℂ) + z.im * Complex.I = (x:ℂ) + z := by
      rw [Complex.ofReal_add, add_assoc, Complex.re_add_im]
    have hF := hf _ hx z.im h₂
    have hG := hg _ hx z.im h₂
    rw [hi] at hF hG
    refine (norm_sub_le _ _).trans ((add_le_add hF hG).trans ?_)
    rw [← two_mul, add_mul, one_mul, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp (N^17),one_le_pow₀ (n := 17) hn]) (Real.exp_pos _).le
  · intro t h₀
    have h := hu (x+t) (by rwa [add_sub_cancel_left])
    rw [Complex.ofReal_add] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
