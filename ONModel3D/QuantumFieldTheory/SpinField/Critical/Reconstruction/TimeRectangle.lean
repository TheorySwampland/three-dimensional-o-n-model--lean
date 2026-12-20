module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeCurve

/-! The lower edge of the simultaneous logarithmic rectangle contributes
at least δ/(8 M sinh π) at i. This is uniform in the number of gaps
and in all real spatial variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open NonzeroQFT
open scoped Real

variable {k : ℕ} {δ M t : ℝ}

def gain (c : ℝ) := c / (8 * Real.sinh Real.pi)

theorem gain_pos {c : ℝ} (hc : 0 < c) : 0 < gain c :=
  div_pos hc (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr Real.pi_pos))

theorem harmonic_lower (hδ : 0 < δ) (hM : δ ≤ M) :
    δ / (8*M) / Real.sinh Real.pi ≤
      Real.sinh (Real.pi / 2 * margin δ M) /
      Real.sinh (Real.pi / 2 * (1 + margin δ M)) := by
  have hp := hδ.trans_le hM
  have ha := margin_pos hδ hp
  have hb := margin_le hδ hM
  have hden := Real.sinh_pos_iff.mpr
    (show 0 < Real.pi / 2 * (1 + margin δ M) by positivity)
  have hden' : Real.sinh (Real.pi / 2 * (1 + margin δ M)) ≤ Real.sinh Real.pi :=
    Real.sinh_le_sinh.mpr (by nlinarith [Real.pi_pos])
  refine (div_le_div_of_nonneg_left (by positivity) hden hden').trans ?_
  apply div_le_div_of_nonneg_right _ hden.le
  have he : δ / (8*M) = Real.pi / 2 * margin δ M := by
    unfold margin
    field_simp
    ring
  rw [he]
  exact Real.self_le_sinh_iff.mpr (by positivity)

theorem propagate {z : Fin k → ℂ} (ht : 0 < t) (hδ : 10*t < δ) (hM : δ ≤ M)
    (hz : ∀ j, δ ≤ (z j).re) (hsize : ‖z‖ ≤ M)
    {F : (Fin k → ℂ) → ℂ} (hd : DifferentiableOn ℂ F (region k t))
    {D c q : ℝ} (hD : 0 ≤ D) (hc : 0 < c)
    (hb : ∀ u ∈ region k t, ‖F u‖ ≤ D)
    (he : ∀ τ : Fin k → ℝ, (∀ j, t < τ j) →
      ‖F (fun j => τ j)‖ ≤ D * Real.exp (-(c * Real.exp (q/16)))) :
    ‖F z‖ ≤ D * Real.exp (-(gain c * (δ/M) * Real.exp (q/16))) := by
  have hδ' : 0 < δ := by linarith
  have ha := margin_pos hδ' (hδ'.trans_le hM)
  have hm := curve_maps ht hδ hM hz hsize
  have hF : DiffContOnCl ℂ (F ∘ curve z) (angularRectangle 1 (1 + margin δ M)) :=
    (hd.comp (curve_differentiable z).differentiableOn hm).diffContOnCl
  have hI : Complex.I ∈ closure (angularRectangle 1 (1 + margin δ M)) := by
    apply subset_closure
    simp [angularRectangle,ha]
  have hbot (w : ℂ) (hw : w ∈ frontier (angularRectangle 1 (1 + margin δ M))) (hi : w.im = 0) :
      ‖(F ∘ curve z) w‖ ≤ D * Real.exp (-(c * Real.exp (q/16))) := by
    have hu := hm (frontier_subset_closure hw)
    have hr : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [Function.comp_apply,hr,curve_real]
    rw [hr,curve_real] at hu
    exact he _ hu
  have h := norm_le_of_angular_rectangle (by positivity : 0 < 1 + margin δ M)
    (half_pos Real.pi_pos) (by ring) (mul_pos hc (Real.exp_pos (q/16))).le
    hF (fun _ h' => hb _ (hm (frontier_subset_closure h'))) hbot hI
  simp only [Function.comp_apply,curve_I,Complex.I_re,Complex.I_im,mul_zero,Real.cos_zero,
    one_mul,add_sub_cancel_left] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hD)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_lower hδ' hM) (by positivity))
  apply le_of_eq
  unfold gain
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
