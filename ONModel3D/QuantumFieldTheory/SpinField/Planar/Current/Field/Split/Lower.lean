module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Geometry

/-! Compare the distant-shell triple moment with its two-visit bound.
Both sides retain the full ordinary box sum squared. It cancels at the
prescribed magnetization without any loss in the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (density_lower both_of_charge_history)
open StatisticalMechanics.PhaseDiagram.Decay.Tensor (shell)

variable {ν : State} {δ A a : ℝ}

private theorem amplitude_multiple (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, b * amplitude ν (2^j) ≤ amplitude ν (2^(k+j)) := by
  obtain ⟨B,hB,hr⟩ := records hν hδ hA hy
  refine ⟨(B * ((2 : ℝ)^k)^2)⁻¹,by positivity,fun j => ?_⟩
  have hij : (2 : ℕ)^j ≤ 2^(k+j) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have ht := hr (k+j) _ (show 0 < (2 : ℕ)^j by positivity) hij
  rw [Real.rpow_two, Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add (2:ℝ),
    mul_div_cancel_right₀ _ (by positivity)] at ht
  rwa [inv_mul_le_iff₀ (by positivity)]

private theorem shell_multiple (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (k : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ j : ℕ,
      e * boxDensity ν (2^j) * amplitude ν (2^j) ≤
        axial ν (2^(k+j)) * amplitude ν (2^(k+j)) := by
  obtain ⟨η,D,_,hη,_,hD,_,hx,_⟩ :=
    both_of_charge_history hν hδ hA (Filter.Eventually.of_forall hy)
  obtain ⟨c,hc,hg⟩ := density_lower hν (by linarith only [hη] : (1 : ℝ) ≤ 3/2+η)
    hD hx (2^k)
  obtain ⟨b,hb,hl⟩ := amplitude_multiple hν hδ hA hy k
  refine ⟨c*b,by positivity,fun j => ?_⟩
  have hj : 0 < (2 : ℕ)^j := by positivity
  have ht := hg _ hj
  rw [← pow_add] at ht
  exact le_trans (le_of_eq (by ring)) (mul_le_mul ht (hl j)
    (mul_nonneg hb.le (amplitude_pos hν _).le) (axial_pos hν _).le)

theorem calibration (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      c * amplitude ν (2^j) ≤ harmonic h := by
  obtain ⟨d,hd,L,c,hc,R₀,ht⟩ := shell_lower hν hδ hA hy
  obtain ⟨k,hk,hkd,hka⟩ := choose_dilation ha hd R₀
  obtain ⟨e,he,hl⟩ := shell_multiple hν hδ hA hy k
  obtain ⟨D,hD,hu⟩ := shell_upper hν a d (2^k) L
  refine ⟨a^2*c*e/D,by positivity,fun j h hh hm => ?_⟩
  have hj : 0 < (2 : ℕ)^j := by positivity
  have hkj : R₀ ≤ 2^(k+j) := hk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hf := shell_far (L := L) (K := 2^k) hν hj (by simpa using hkd)
    (by simpa using hka) hm
  have hu' := hu _ hj h hh hm hf
  rw [← pow_add] at hu'
  have ht' := (mul_le_mul_of_nonneg_left (ht _ hkj) (sq_nonneg _)).trans hu'
  have hdens := boxDensity_pos hν hj
  have hvol : ((↑((2:ℕ)^j) : ℝ))^6 ≤ ((2:ℝ)^(k+j))^6 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..)) _
  have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hvol hc.le) (hl j)
    (mul_nonneg (mul_nonneg he.le hdens.le) (amplitude_pos hν _).le) (by positivity)
  rw [hm,mul_pow,Real.sq_sqrt hdens.le,mul_assoc (c * _)] at ht'
  have hb := (mul_le_mul_of_nonneg_left hbound (mul_nonneg (sq_nonneg a) hdens.le))
  have hx := boxSum_pos hν (2^j)
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  apply le_of_mul_le_mul_right _ (pow_pos hx 2)
  refine le_trans ?_ ((hb.trans ht').trans_eq (by ring))
  · unfold boxDensity
    exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
