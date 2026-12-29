module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The two selected negative labels may coincide. Use the pointwise
split estimate before its averaging step. The scale exponent is
controlled by the one-sided bound on charge weight alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward

open Filter NonGaussian Long.Range
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (fourPoint fourPoint_swap)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Thermal.Length
open Thermal.Length.Ratio.Mark (slope)

variable {τ : Length.Band} {k i j : ℕ} {C U ε : ℝ}
local notation "ν" => XY.freeState τ

def SplitBound (τ : Length.Band) (j k : ℕ) (a D ε : ℝ) : Prop :=
  ∀ z, ∀ e ∈ Length.ends a D j z,
    ∀ x y : Site, dist x z ≤ 3 * (2:ℝ)^(j-k) → dist y z ≤ 3 * (2:ℝ)^(j-k) →
    fourPoint (XY.freeState τ) x y e.1 e.2 ≤ ε * axial (XY.freeState τ) (2^j)^2

private theorem records (hb : Bounds) :
    ∃ C ≥ (1:ℝ), ∀ (τ : Length.Band) (j : ℕ), (2:ℝ)^j * m τ ≤ 1 →
      Charge.Regular (amplitude (XY.freeState τ)) (-slope) C (2^j) := by
  let C := (2:ℝ)^(3/2:ℝ) * hb.D
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow one_le_two (by norm_num)) hb.hD
  refine ⟨C,hC,fun τ j hm => ?_⟩
  have hν := Return.Active.band τ
  have h : Charge.Regular (amplitude (XY.freeState τ)) (-(3/2)) C (2^j) := by
    apply (regular_iff_weight (by positivity)).mpr
    refine (weight_le_dyadicWeight hν.amplitude_pos hν.amplitude_antitone
      (by norm_num : (0:ℝ) ≤ 3/2) j).trans ?_
    have hw := (hb.record τ j hm).width j 0 (by omega)
    simp only [pow_zero,Real.one_rpow,mul_one] at hw
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  intro r hr hl
  have hp : 0 < (↑(2^j:ℕ):ℝ) := by positivity
  exact (h _ hr hl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (div_pos (Nat.cast_pos.mpr hr) hp) ((div_le_one hp).mpr (Nat.cast_le.mpr hl))
      (by linarith only [Ratio.Mark.slope_gt])) (zero_le_one.trans hC)) (hν.amplitude_pos _).le)

/-- The charge-to-magnetic ratio decays uniformly inside the mass window. -/
theorem ratio (hb : Bounds) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (τ : Length.Band) (j : ℕ), k ≤ j → (2:ℝ)^j * m τ ≤ 1 →
      relative τ j ≤ ε * relative τ (j-k) := by
  have ht := (tendsto_rpow_atTop (mul_pos two_pos hb.hη)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [ht.eventually_ge_atTop (hb.C / ε)] with k hk τ j hj hm
  change hb.C / ε ≤ ((2:ℝ)^k)^(2*hb.η) at hk
  have h := (hb.powers τ τ.property (2^(j-k)) (2^j) (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) (by simpa using hm)).2.2.2
  have heq : (↑(2^(j-k):ℕ):ℝ) / ↑(2^j:ℕ) = ((2:ℝ)^k)⁻¹ := by
    push_cast
    rw [div_eq_iff (by positivity),mul_comm,← div_eq_mul_inv,eq_div_iff (by positivity),
      ← pow_add,Nat.sub_add_cancel hj]
  rw [heq,Real.inv_rpow (by positivity),← div_eq_mul_inv] at h
  apply (div_le_iff₀ (relative_pos (in_band τ.property).1 (j-k))).mp
  exact h.trans ((div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hk))

private theorem split_charge {f : ℝ} (hC : 0 < C) (hU : 0 < U)
    (hr : Charge.Regular (amplitude ν) (-slope) C (2^j))
    (he : relative τ j ≤ ε / (U*C) * relative τ i)
    (hf : f * relative τ i ≤ U * axial ν (2^j) * NearLeg.width ν slope j) :
    f ≤ ε * axial ν (2^j)^2 := by
  have hw : NearLeg.width ν slope j ≤ C * amplitude ν (2^j) :=
    (dyadicWeight_le_weight ..).trans ((regular_iff_weight (by positivity)).mp hr)
  have hg := (Return.Active.band τ).axial_pos (2^j)
  have ha : amplitude ν (2^j) ≤ ε / (U*C) * relative τ i * axial ν (2^j) :=
    (div_le_iff₀ hg).mp he
  apply le_of_mul_le_mul_right _ (relative_pos (in_band τ.property).1 i)
  refine (hf.trans (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left ha hC.le))
    (mul_pos hU hg).le)).trans_eq ?_
  field_simp

theorem split_bound (hb : Bounds) {a : ℝ} (ha : 0 < a) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (τ : Length.Band) (j : ℕ), k ≤ j → (2:ℝ)^j * m τ ≤ 1 →
      SplitBound τ j k a D ε := by
  obtain ⟨C,hC,hr⟩ := records hb
  obtain ⟨J,U,hU,h⟩ := Length.Split.point hb.hc hb.density hC ha D 1
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop J,ratio hb (div_pos he (mul_pos hU hC'))]
    with k hk hk' τ j hj hm z e h₁ x y hx hy
  have hml := dyadic_mono (in_band τ.property) (Nat.sub_le j k) hm
  rw [fourPoint_swap]
  refine split_charge hC' hU (hr τ j hm) (hk' τ j hj hm) ?_
  refine h τ (j-k) j (by omega) hm (hr τ _ hml) z e h₁ x ?_ y ?_
  · rw [Length.Split.mem,← dist_eq_norm]
    simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat] using hx
  rw [Length.Split.mem,← dist_eq_norm]
  simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
end
