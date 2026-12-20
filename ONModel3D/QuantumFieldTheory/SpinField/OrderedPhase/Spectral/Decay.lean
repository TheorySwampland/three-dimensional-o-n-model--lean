module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.DecayStep
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Difference

/-! On the scaled frequency cell choose a largest coordinate. The first
difference controls the transform times the frequency norm. Adding the
bound for the original samples also covers the zero frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open QFTInfra.Foundation Critical Real

theorem exists_sampledTransform_decay (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Spacing, a.val ≤ 1 → ∀ q : Point 2, a.val • q ∈ frequencyCell →
      ‖sampledTransform a f q‖ ≤ C / (1 + ‖q‖) := by
  obtain ⟨D,hD,H⟩ := exists_difference_bound f hf
  refine ⟨D + π / 2 * D,by positivity,?_⟩
  intro a ha q hq
  have ha0 : 0 < a.val := a.property
  obtain ⟨h₀,h₁⟩ := H a ha
  have hb : ‖sampledTransform a f q‖ ≤ D := by
    refine (sampledTransform_le_sum a f q).trans
      ((mul_le_mul_of_nonneg_left h₀ (pow_nonneg ha0.le 3)).trans_eq ?_)
    field_simp
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => ‖q j‖) Finset.univ_nonempty
  have hm : |q i| = ‖q‖ := by
    rw [← Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm q i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _))
  have hc : ‖q‖ * ‖sampledTransform a f q‖ ≤ π / 2 * D := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 / π * a.val by positivity)).mp
    have hd := (sampledTransform_le_difference a f q i hq).trans
      (mul_le_mul_of_nonneg_left (h₁ i) (pow_nonneg ha0.le 3))
    rw [abs_mul,abs_of_pos ha0,hm] at hd
    calc
      _ = 2 / π * (a.val * ‖q‖) * ‖sampledTransform a f q‖ := by ring
      _ ≤ a.val^3 * (D / a.val^2) := hd
      _ = _ := by field_simp
  rw [le_div_iff₀ (by positivity),mul_comm,add_mul,one_mul]
  exact add_le_add hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
