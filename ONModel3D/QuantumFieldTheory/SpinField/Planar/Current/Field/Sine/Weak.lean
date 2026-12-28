module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.History
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! An upper neutral-charge comparison at one fixed magnetization level
extends to all smaller levels. In a smaller fixed interval it holds
simultaneously at every earlier dyadic radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (density_upper)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {a B h : ℝ}

theorem neutral_le_one (hh : 0 < h) (x : Site) : Charge.kernel (state h) x ≤ 1 :=
  le_of_tendsto' (neutral_limit hh x)
    fun _ => StatisticalMechanics.PhaseDiagram.XY.Current.fourier_le_one _ _ _

theorem neutral_weak (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ D * Charge.axial ν (2^j) := by
  have hm₁ := magnet_pos zero_lt_one
  obtain ⟨R,hR⟩ := exists_nat_gt (a^2 * slidingConstant * boxDensity ν 1 / magnet 1 ^ 2)
  have hr : 0 < Charge.axial ν R := kernel_pos hν _
  refine ⟨max 1 (max B (Charge.axial ν R)⁻¹),le_max_left ..,fun j h hh hm => ?_⟩
  let s := (2:ℕ)^j
  have hs : 1 ≤ s := one_le_pow₀ one_le_two
  have hu := boxDensity_pos hν hs
  have hz := Charge.axial_nonneg hν s
  rcases le_total s R with hl|hl
  · refine (neutral_le_one hh (Pi.single 0 (s:ℤ))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right B _).trans (le_max_right 1 _)) hz)
    rw [le_inv_mul_iff₀ hr,mul_one]
    exact Charge.axial_antitone hν hl
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht : a * Real.sqrt (boxDensity ν s) < magnet 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 hm₁.le
    rw [mul_pow,Real.sq_sqrt hu.le]
    have hg := density_upper hν (show 1 ≤ (1:ℕ) from le_rfl) hs
    rw [Nat.cast_one] at hg
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg a)).trans_lt ?_
    have ht' := (div_lt_iff₀ (sq_pos_of_pos hm₁)).mp
      (hR.trans_le (Nat.cast_le.mpr hl))
    field_simp
    linarith only [ht']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_max_left B _).trans (le_max_right 1 _)) hz)
  rcases hm.eq_or_lt with he|he
  · exact hk j h hh he
  obtain ⟨k,hk₁,_,hk₂⟩ := attain_fraction zero_lt_one
    (div_pos (mul_pos ha (Real.sqrt_pos.mpr hu)) hm₁) ((div_lt_one hm₁).mpr ht)
  rw [div_mul_cancel₀ _ hm₁.ne'] at hk₂
  have hhk : h ≤ k := le_of_not_ge fun hkh => he.not_ge (hk₂.ge.trans (magnet_mono hk₁ hkh))
  exact (neutral_mono hh hhk _).trans (hk j k hk₁ hk₂)

theorem neutral_inner (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j)) :
    ∃ e D : ℝ, 0 < e ∧ 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ, 0 < h →
      magnet h ≤ e * Real.sqrt (boxDensity ν s) →
      ∀ i : ℕ, 2^i ≤ s → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i) := by
  obtain ⟨D,hD,hk'⟩ := neutral_weak hν ha hk
  have hc := slidingConstant_pos
  refine ⟨a / Real.sqrt slidingConstant,D,by positivity,hD,fun s hs h hh hm i hi =>
    hk' i h hh (hm.trans ?_)⟩
  have hu := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht : boxDensity ν s ≤ slidingConstant * boxDensity ν (2^i) := by
    refine (density_upper hν (one_le_pow₀ one_le_two) hi).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le ((div_le_one hs').mpr (Nat.cast_le.mpr hi))) hu.le
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hc.le,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
