module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Scale

/-! Interpolate the time moments at a large fixed multiple of the
unknown charge amplitude. The first moment has the required small
factor by reflecting a real field leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (density_lower both_of_charge_history)

variable {ν : State} {δ A M K : ℝ}

private theorem parameters (hM : 0 < M) (hK : 0 < K) :
    ∃ N ε : ℝ, 0 < N ∧ 0 < ε ∧ M * (N * ε + K/N^2 + ε^2) ≤ 1/2 := by
  let N := 1 + 8*M*K
  let ε := (1 + 8*M*N)⁻¹
  have hn : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hN := zero_lt_one.trans_le hn
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have h₁ : 8*M*N*ε ≤ 1 := by
    rw [show ε = (1 + 8*M*N)⁻¹ from rfl,← div_eq_mul_inv,div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  have h₂ : 8*M*(K/N^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact (show 8*M*K ≤ N from le_add_of_nonneg_left zero_le_one).trans
      (by rw [sq]; exact le_mul_of_one_le_right hN.le hn)
  have h₃ : ε^2 ≤ N*ε := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (he₁.trans hn) he.le
  exact ⟨N,ε,hN,he,by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hM.le]⟩

theorem small_field (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν s) →
      harmonic h ≤ ε * Real.sqrt (Charge.axial (state h) s) := by
  obtain ⟨η,D,_,hη,_,hD,_,hx,_⟩ :=
    both_of_charge_history hν hδ hA (Filter.Eventually.of_forall hy)
  obtain ⟨c,hc,hg⟩ := density_lower hν (by linarith only [hη] : (1:ℝ) ≤ 3/2+η) hD hx 1
  simp only [one_mul] at hg
  refine ⟨ε * Real.sqrt c / 2,by positivity,fun s hs h hh hm => ?_⟩
  have hk := axial_pos hν hh s
  have hu := boxDensity_pos hν hs
  have h₁ := pow_le_pow_left₀ (magnet_pos hh).le hm 2
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hu.le] at h₁
  have h₂ : 4 * magnet h ^ 2 ≤ ε^2 * axial ν s := by
    linarith only [h₁,mul_le_mul_of_nonneg_left (hg _ hs) (sq_nonneg ε)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hk.le]
  apply le_of_mul_le_mul_right _ (Threshold.axial_pos hν s)
  exact (harmonic_sq hν hh s).trans ((mul_le_mul_of_nonneg_right h₂ hk.le).trans_eq (by ring))

theorem absorb (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hK : 0 < K) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      Fourth hh (box (2*2^j)) (K * clock (2^j) h ^ 4) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j) := by
  obtain ⟨M,hM,hl⟩ := axial_bound hν hδ hA
  obtain ⟨N,ε,hN,he,hsmall⟩ := parameters hM hK
  obtain ⟨a,ha,hg⟩ := small_field hν hδ hA hy he
  refine ⟨a,2*M,ha,by positivity,fun j h hh hm hq => ?_⟩
  have hs : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  let k := Charge.axial (state h) (2^j)
  have hk : 0 < k := axial_pos hν hh _
  have hu : harmonic h ≤ ε * Real.sqrt k := hg _ hs _ hh hm
  have ht := hl _ hs (hy j) h hh K hK hq N hN
  have h₁ : N * Real.sqrt k * harmonic h ≤ N * ε * k := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ N * Real.sqrt k)).trans_eq ?_
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hk.le]
  have h₂ := pow_le_pow_left₀ (harmonic_pos hh).le hu 2
  rw [mul_pow,Real.sq_sqrt hk.le] at h₂
  change k ≤ _
  change k ≤ M * (Charge.axial ν (2^j) +
    N * Real.sqrt k * harmonic h + K/N^2 * k + harmonic h^2) at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hsmall hk.le,
    mul_le_mul_of_nonneg_left h₁ hM.le,mul_le_mul_of_nonneg_left h₂ hM.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
