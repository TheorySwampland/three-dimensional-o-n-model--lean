module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Local

/-! The positive-field lower calibration from the true charge history.
This also treats magnetizations larger than the prescribed level and
gives an all-radius lower bound for the second harmonic at the box dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)

variable {ν : State} {δ A a B : ℝ}

theorem harmonic_lower (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      a * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      c * amplitude ν (2^j) ≤ harmonic h := by
  obtain ⟨c,hc,hl⟩ := Split.calibration hν hδ hA hy ha
  refine ⟨c,hc,fun j h hh hm => ?_⟩
  rcases hm.eq_or_lt with he|he
  · exact hl j h hh he.symm
  have hu := boxDensity_pos hν (show 0 < (2 : ℕ)^j by positivity)
  have hp := magnet_pos hh
  obtain ⟨v,hv,hvh,hv'⟩ := attain_fraction hh
    (div_pos (mul_pos ha (Real.sqrt_pos.mpr hu)) hp) ((div_lt_one hp).mpr he)
  rw [div_mul_cancel₀ _ hp.ne'] at hv'
  exact (hl j v hv hv').trans (harmonic_mono hv hvh.le)

/-- No upper bound on a positive-field quantity is needed here. -/
theorem harmonic_dose_lower (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
      c * amplitude ν s ≤ harmonic (dose ν s) := by
  obtain ⟨a,ha,hg⟩ := dose_lower hν
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA hy ha
  obtain ⟨B,hB,hr⟩ := Split.records hν hδ hA hy
  refine ⟨c/(B*4),by positivity,fun s hs => ?_⟩
  let j := Nat.log 2 s + 1
  have hR : s ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hR' : 2^j ≤ 2*s := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hm := hl j _ (dose_pos hν (hs.trans hR)) (hg _ (hs.trans hR))
  refine le_trans ?_ (hm.trans
    (harmonic_mono (dose_pos hν (hs.trans hR)) (dose_anti hν hs hR)))
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht : ((↑((2:ℕ)^j) : ℝ) / s)^((2:ℝ)) ≤ 4 := by
    rw [Real.rpow_two]
    exact (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hs').mpr (show (↑((2:ℕ)^j) : ℝ) ≤ 2*s by exact_mod_cast hR')) 2).trans_eq
      (by norm_num)
  have he := (hr j s hs hR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hB.le) (amplitude_pos hν _).le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left he hc.le).trans_eq (by ring)

/-- Only the upper neutral-charge comparison and the small-work
fourth-power estimate remain in the physical field test. -/
theorem test_of_neutral (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a) (hB : 0 < B)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j))
    (hcost : ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
      (h * ∑ z, periodicResponse L h z) ^ 4 ≤
        C * Real.sqrt (work (2^j) h) * harmonic h ^ 4 + ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  obtain ⟨c,hc,hl⟩ := Split.calibration hν hδ hA hy ha
  obtain ⟨D,hD,hu⟩ := upper_calibration hν hδ hA hy ha hB hk
  refine test_of_history hν hδ hA hy ha hc hD
    (fun j v hv hm => ⟨hl j v hv hm,hu j v hv hm⟩) fun b hb => ?_
  obtain ⟨C,hC,ht⟩ := hcost b hb
  exact ⟨C ^ (1 / 4 : ℝ),by positivity,fun j v hv h₁ h₂ hw =>
    slope_of_periodic hv (show 0 < (2 : ℕ)^j by positivity) hC (ht j v hv h₁ h₂ hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
