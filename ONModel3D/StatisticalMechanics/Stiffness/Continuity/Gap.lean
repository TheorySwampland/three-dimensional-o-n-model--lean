module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Trig

/-! Resolvent integrals of a tame density change at a bounded rate as long as
the resolvents stay away from their poles on the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped ComplexConjugate Topology

theorem resolvent_sub_le {A A' w w' : ℂ} {s σ δ : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hσ : 0 < σ)
    (h1 : σ ≤ 1) (hw : σ ≤ ‖1 - w * (s:ℂ)‖) (hw' : σ ≤ ‖1 - w' * (s:ℂ)‖) (hA' : ‖A'‖ ≤ 1)
    (hA : ‖A - A'‖ ≤ δ) (hd : ‖w - w'‖ ≤ δ) :
    ‖A * (1 - w * (s:ℂ))⁻¹ - A' * (1 - w' * (s:ℂ))⁻¹‖ ≤ 2 * δ / σ ^ 2 := by
  have hn : 1 - w * (s:ℂ) ≠ 0 := norm_pos_iff.mp (hσ.trans_le hw)
  have hn' : 1 - w' * (s:ℂ) ≠ 0 := norm_pos_iff.mp (hσ.trans_le hw')
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hA
  have hi : ‖(1 - w * (s:ℂ))⁻¹‖ ≤ σ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hσ hw
  have hi' : ‖(1 - w' * (s:ℂ))⁻¹‖ ≤ σ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hσ hw'
  have hσi : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ).mpr h1
  have he : A * (1 - w * (s:ℂ))⁻¹ - A' * (1 - w' * (s:ℂ))⁻¹ =
      (A - A') * (1 - w * (s:ℂ))⁻¹ +
        A' * ((w - w') * (s:ℂ)) * ((1 - w * (s:ℂ))⁻¹ * (1 - w' * (s:ℂ))⁻¹) := by
    have h3 : (1 - w * (s:ℂ))⁻¹ - (1 - w' * (s:ℂ))⁻¹ =
        ((w - w') * (s:ℂ)) * ((1 - w * (s:ℂ))⁻¹ * (1 - w' * (s:ℂ))⁻¹) := by
      rw [inv_sub_inv hn hn',div_eq_mul_inv,mul_inv]
      ring
    linear_combination A' * h3
  have hsn : ‖(s:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact hs.2
  have h2 : ‖A' * ((w - w') * (s:ℂ))‖ ≤ δ := by
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hA').trans
      ((mul_le_of_le_one_right (norm_nonneg _) hsn).trans hd)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (A - A'),norm_mul _ ((1 - w * (s:ℂ))⁻¹ * _),norm_mul (1 - w * (s:ℂ))⁻¹]
  calc
    _ ≤ δ * (σ⁻¹ * σ⁻¹) + δ * (σ⁻¹ * σ⁻¹) := by
      refine add_le_add (mul_le_mul hA (hi.trans ?_) (norm_nonneg _) hδ)
        (mul_le_mul h2 (mul_le_mul hi hi' (norm_nonneg _) (by positivity)) (by positivity) hδ)
      exact le_mul_of_one_le_right (by positivity) hσi
    _ = _ := by
      rw [div_eq_mul_inv,pow_two,mul_inv]
      ring

/-- Difference of two resolvent integrals of a tame density. -/
theorem Tame.resolvent_sub {M σ δ : ℝ} {K : Torus → ℂ} {v : Site} {A A' w w' : ℂ}
    (h : Tame M (fun j => ∫ t, wave v t ^ j * K t ∂haar)) (hK : Integrable K haar)
    (hw1 : ‖w‖ < 1) (hw1' : ‖w'‖ < 1) (hσ : 0 < σ) (h1 : σ ≤ 1)
    (hw : ∀ s ∈ Set.Icc (0:ℝ) 1, σ ≤ ‖1 - w * (s:ℂ)‖)
    (hw' : ∀ s ∈ Set.Icc (0:ℝ) 1, σ ≤ ‖1 - w' * (s:ℂ)‖) (hA' : ‖A'‖ ≤ 1)
    (hA : ‖A - A'‖ ≤ δ) (hd : ‖w - w'‖ ≤ δ) :
    ‖A * (∫ t, (1 - w * wave v t)⁻¹ * K t ∂haar) -
      A' * ∫ t, (1 - w' * wave v t)⁻¹ * K t ∂haar‖ ≤ 2 * δ / σ ^ 2 * M := by
  have hs {z : ℂ} (hz : ‖z‖ < 1) : Summable fun j : ℕ => ‖z ^ j‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hq : Summable fun j : ℕ => ‖A * w ^ j - A' * w' ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (((hs hw1).mul_left ‖A‖).add ((hs hw1').mul_left ‖A'‖))
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul])
  have hr := ((hasSum_resolvent hK hw1 (v := v)).mul_left A).sub
    ((hasSum_resolvent hK hw1' (v := v)).mul_left A')
  have ht := (h (fun j => A * w ^ j - A' * w' ^ j) hq (2 * δ / σ ^ 2) fun s => ?_).2
  · refine Eq.trans_le ?_ ht
    rw [← hr.tsum_eq]
    refine congrArg _ (tsum_congr fun j => ?_)
    ring
  · have hsn : ‖((s:ℝ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg s.2.1]
      exact s.2.2
    have hl {z : ℂ} (hz : ‖z‖ < 1) : ‖z * ((s:ℝ):ℂ)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hsn).trans_lt hz
    have hg := ((hasSum_geometric_of_norm_lt_one (hl hw1)).mul_left A).sub
      ((hasSum_geometric_of_norm_lt_one (hl hw1')).mul_left A')
    have he : ∑' j : ℕ, (A * w ^ j - A' * w' ^ j) * ((s:ℝ):ℂ) ^ j =
        A * (1 - w * ((s:ℝ):ℂ))⁻¹ - A' * (1 - w' * ((s:ℝ):ℂ))⁻¹ := by
      rw [← hg.tsum_eq]
      refine tsum_congr fun j => ?_
      rw [mul_pow,mul_pow]
      ring
    rw [he]
    exact resolvent_sub_le s.2 hσ h1 (hw s s.2) (hw' s s.2) hA' hA hd

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
