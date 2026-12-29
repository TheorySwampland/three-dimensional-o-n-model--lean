module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Lower

/-! Continuity of the detected singlet energy. The upward estimate
uses only a total variation bound and a fixed-separation covariance.
The shrinking records supply the reverse inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power)

variable {P : FieldLaw 2} {G : ℝ → ℝ} {η W D : ℝ} {H A : Dipole}
  {E : FieldLaw 2 → ℝ} {m : ℝ → ℝ → ℝ}

theorem continuous (ho : Reheat.Orbit P G η)
    (hs : ∀ Y ∈ cluster P G, ∃ Δ : ℝ, Scales Y Δ) (hD : 0 ≤ D)
    (hr : ∀ Y ∈ cluster P G, ∀ Δ, Scales Y Δ →
      ∃ α > (0:ℝ), ∃ a > (0:ℝ), Radial Y H A Δ (E Y) α a 1 D)
    (hW : 0 < W) (hw : WallBound m W)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ covariance P G H A r s ∧ covariance P G H A r s ≤ W * m r s)
    (hproj : ∀ Y ∈ cluster P G, ∃ p ≥ E Y, Detects P G m H A Y (E Y) p) :
    ContinuousOn E (cluster P G) := by
  have hl := lower (E := E) ho hs (fun Y hY Δ hΔ => by
    obtain ⟨α,hα,a,ha,hr'⟩ := hr Y hY Δ hΔ
    exact ⟨α,hα,a,ha,D,hr'⟩) hW hw hc hproj
  let F (k : ℕ) (Y : FieldLaw 2) := covariance Y (Reheat.profile Y) H A 1 (2^k)
  have hf (k : ℕ) : ContinuousOn (F k) (cluster P G) :=
    ho.continuousOn_covariance (ho.extracts hs) H A zero_lt_one (by positivity)
  have heq (Y) (hY : Y ∈ cluster P G) (Δ) (hΔ : Scales Y Δ) (k : ℕ) :
      F k Y = reading Y H A Δ k := by
    unfold F reading covariance
    rw [ho.power hY hΔ _ zero_lt_one,ho.power hY hΔ _ (show (0:ℝ) < 2^k by positivity)]
  have hu (Y) (hY : Y ∈ cluster P G) (k : ℕ) :
      power (E Y) k * F k Y ≤ F 0 Y + 2*D := by
    obtain ⟨Δ,hΔ⟩ := hs Y hY
    obtain ⟨α,hα,a,_,hh⟩ := hr Y hY Δ hΔ
    rw [heq Y hY Δ hΔ k,heq Y hY Δ hΔ 0]
    have h₀ := (abs_le.mp (hh.error 0)).1
    have h₁ := (abs_le.mp (hh.error k)).2
    have h₂ : ((2:ℝ)^k)^(-(4*α)) * D ≤ D :=
      mul_le_of_le_one_left hD (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_pow₀ one_le_two) (by linarith only [hα]))
    unfold power reading
    simp only [pow_zero,Real.one_rpow,one_mul] at h₀ ⊢
    linarith only [h₀,h₁,h₂]
  intro Q hQ
  refine tendsto_order.mpr ⟨hl Q hQ,fun b hb => ?_⟩
  obtain ⟨Δ,hΔ⟩ := hs Q hQ
  obtain ⟨α,hα,a,ha,hh⟩ := hr Q hQ Δ hΔ
  obtain ⟨k,hk⟩ := ((growth hh hα ha hb).eventually_gt_atTop (F 0 Q + 2*D)).exists
  rw [← heq Q hQ Δ hΔ k] at hk
  have hp : 0 < F k Q := by
    by_contra! hs'
    have h' := mul_le_mul_of_nonpos_right (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (n := k) one_le_two) hb.le) hs'
    exact hk.not_ge (h'.trans (hu Q hQ k))
  filter_upwards [self_mem_nhdsWithin,(hf k Q hQ).tendsto.eventually_const_lt hp,
    ((hf 0 Q hQ).tendsto.add_const (2*D)).eventually_lt
      ((hf k Q hQ).tendsto.const_mul (power b k)) hk] with Y hY hp' hlt
  exact lt_of_not_ge fun hb' => hlt.not_ge ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (n := k) one_le_two) hb') hp'.le).trans (hu Y hY k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
