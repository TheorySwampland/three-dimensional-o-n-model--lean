module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The only additional obstruction to the strict second-harmonic
power is a flat sequence with vanishing scaled mass. All constants
are uniform over the initial integer interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open NonGaussian.Qualification (amplitude)

variable {β D K A η C c : ℝ} {i j N : ℕ} {z : Site} {e : Site × Site}

variable {M : ℝ}

open NonGaussian.Budget (logb_two_pow)

theorem Step.dyadic {k : ℕ} (hs : Step D k) (hk : 0 < k)
    (hM : 1 ≤ M) (h : Comparison D M) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hij : i ≤ j) (hw : (2:ℝ)^j * m β ≤ D) :
    leg β i ≤ (2:ℝ)^((1+Real.logb 2 M)/2) *
      ((2:ℝ)^j/2^i)^(3/2-(k:ℝ)⁻¹/2) * leg β j := by
  have hβ := (in_band hb).1
  have hi := leg_pos hβ i
  have hj := leg_pos hβ j
  have ht := hs.logarithm hk hM h hb hij hw
  rw [weight,weight,Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow] at ht
  simp only [Real.logb_pow,Real.logb_self_eq_one one_lt_two,Nat.cast_ofNat,mul_one] at ht
  apply (Real.logb_le_logb one_lt_two hi (by positivity)).mp
  rw [Real.logb_mul (by positivity) hj.ne',Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow two_pos (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow]
  rw [div_eq_mul_inv] at ht
  linarith only [ht]

def Strict (D α L : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ, 1 ≤ r → r ≤ R → (R:ℝ)*m β ≤ D →
    amplitude (XY.freeState β) r / amplitude (XY.freeState β) R ≤ L*((R:ℝ)/r)^(3/2-α)

private theorem rounded {k r R : ℕ} (hs : Step D k) (hk : 0 < k)
    (hM : 1 ≤ M) (h : Comparison D M) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hw : (R:ℝ)*m β ≤ D) :
    amplitude (XY.freeState β) r ≤ (2:ℝ)^((1+Real.logb 2 M)/2) *
      (2*((R:ℝ)/r))^(3/2-(k:ℝ)⁻¹/2) * leg β (Nat.log 2 R) := by
  have hβ := in_band hb
  have hh := hs.dyadic hk hM h hb (Nat.log_mono_right hrR)
    (dyadic_window hβ (hr.trans hrR) hw)
  have hx := Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  apply (Ratio.amplitude_antitone hβ.1.le hx).trans (hh.trans _)
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hn : (2:ℝ)^(Nat.log 2 R) ≤ R := by
    exact_mod_cast Nat.pow_log_le_self 2 (show R ≠ 0 by omega)
  have hu : (r:ℝ) ≤ 2 * (2:ℝ)^(Nat.log 2 r) := by
    rw [mul_comm,← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have hk' := inv_le_one_of_one_le₀ (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  apply mul_le_mul_of_nonneg_right _ (leg_pos hβ.1 _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hr']
  exact (mul_le_mul hn hu hr'.le hR.le).trans_eq (by ring)

def NoFlat : Prop := ∀ b u H, 0 < H → Plateau b u H → False

theorem power (h : Meeting D) (hs : Length.Return.Powers D η C)
    (hη : 0 < η) (huη : η ≤ 1/4) (hC : 0 < C) (hd : Density D c) (hc : 0 < c) (hn : NoFlat) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ Strict D α L := by
  obtain ⟨M,hM,hm⟩ := comparison h hs hη hC hd hc
  have hh : ∃ k > 0, Step D k := by
    by_contra h'
    obtain ⟨b,u,hb⟩ := taper hM hm h'
    have hp := zero_lt_one.trans_le hM
    exact hn b u _ (by positivity) hb
  obtain ⟨k,hk,hk'⟩ := hh
  have hp := Critical.pointDecayConstant_pos
  let α := (k:ℝ)⁻¹/2
  let a := (2:ℝ)^((1+Real.logb 2 M)/2)
  let B := C*(Critical.pointDecayConstant*C/c) * (2:ℝ)^(5/2-3*η)
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨α,a*2^(3/2-α)*B,by unfold α; positivity,by positivity,?_⟩
  intro β hb r R hr hrR hw
  have hβ := in_band hb
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let j := Nat.log 2 R
  have hj : 2^j ≤ R := Nat.pow_log_le_self _ (by omega)
  have hl := (hs.second hC hd hc hb (one_le_pow₀ one_le_two) hj hw).2
  have hi : 0 < amplitude (XY.freeState β) R := Ratio.amplitude_pos hβ.1 _
  have hu : (R:ℝ)/(↑(2^j : ℕ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hw' : R < 2 * (2^j) := by
      rw [mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    exact_mod_cast hw'.le
  have hq : leg β j ≤ B * amplitude (XY.freeState β) R := by
    apply (div_le_iff₀ hi).mp
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (by positivity) hu (by linarith)
  have ho := rounded hk' hk hM hm hb hr hrR hw
  rw [Real.mul_rpow zero_le_two (div_pos hR hr').le] at ho
  apply (div_le_iff₀ hi).mpr
  exact ho.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq
    (by unfold a α; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
