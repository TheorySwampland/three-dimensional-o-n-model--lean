module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Rectangle

/-! The existing rectangle barrier and cutoff telescope apply with one uniform loss factor after the initial height delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Complex

theorem telescope {a freq b D : ℝ} (ha : 0 < a) (hf : 0 < freq)
    (hangle : freq*a = Real.pi/2) (hb : 0 < b) (hD : 0 ≤ D)
    (u : ℕ → ℂ → ℂ) {L : ℂ}
    (hlim : Filter.Tendsto (fun j => u j (b * I)) Filter.atTop (𝓝 L))
    (hzero : ‖u 0 (b*I)‖ ≤ D)
    (hd : ∀ j, DiffContOnCl ℂ (fun z => u (j+1) z - u j z) (angularRectangle a (b+1)))
    (hedge : ∀ j z, z ∈ frontier (angularRectangle a (b+1)) → ‖u (j+1) z-u j z‖ ≤ D*256^j)
    (hbottom : ∀ j z, z ∈ frontier (angularRectangle a (b+1)) → z.im = 0 →
      ‖u (j+1) z-u j z‖ ≤ (D*256^j)*Real.exp (-Real.exp (loss freq b + 128*4^j))) :
    ‖L‖ ≤ D * (1 + 20 * (1 + 0)) := by
  apply norm_limit_of_dyadic_cutoff (s := 0) le_rfl hD hlim hzero
  intro j
  have hz : (b:ℂ)*I ∈ angularRectangle a (b+1) := by
    change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_self, mul_one, add_zero, mem_Ioo]
    exact ⟨⟨neg_lt_zero.mpr ha, ha⟩, hb, by linarith⟩
  have h := norm_le_of_angular_rectangle (by linarith : 0 < b+1) hf hangle
    (Real.exp_nonneg (loss freq b + 128*4^j)) (hd j) (hedge j) (hbottom j) (subset_closure hz)
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, mul_one, add_zero,
    Real.cos_zero, one_mul, add_sub_cancel_left] at h
  rw [sub_zero]
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  apply le_trans _ (absorb j)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (harmonic hf hb.le j))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
