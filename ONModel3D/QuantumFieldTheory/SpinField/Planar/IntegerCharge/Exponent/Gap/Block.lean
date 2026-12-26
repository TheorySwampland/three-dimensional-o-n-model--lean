module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Log
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair

/-! For one sufficiently long fixed offset the outer charge record
bounds the increment at the selected scales. The same comparison
then bounds that entire block at every sufficiently late scale.
Summing the blocks gives the charge record at the larger tilt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap

open NonGaussian Scaling Scaling.Collision Filter
open Growth.History (mass density charge smooth_charge smooth_le_iff)
open Qualification (amplitude amplitude_pos amplitude_antitone)
open Long.Range (regular_log regular_iff_weight self_le_dyadicWeight weight_le_dyadicWeight)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ H : ℝ}

private theorem step (h : Magnetic ν S z μ Δ) :
    ∃ B : ℝ, ∀ i : ℕ, |-charge ν (i+1) - -charge ν i| ≤ B := by
  obtain ⟨C,hC,hreg⟩ := h.wide
  refine ⟨Real.logb 2 C + 11/4,fun i => ?_⟩
  have hi : charge ν (i+1) ≤ charge ν i :=
    Real.logb_le_logb_of_le one_lt_two (amplitude_pos h.free _)
      (amplitude_antitone h.free (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i)))
  rw [neg_sub_neg, abs_of_nonneg (sub_nonneg.mpr hi)]
  have he := regular_log (amplitude_pos h.free) (zero_lt_one.trans_le hC)
    (hreg (i+1)) (Nat.le_succ i)
  rw [Nat.cast_succ] at he
  unfold charge
  linarith only [he]

private theorem block (h : Magnetic ν S z μ Δ) (hr : Select ν H)
    (ht : Compare ν initial H) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ i : ℕ in atTop, -charge ν (i+m) - -charge ν i ≤ 7/4 * m := by
  obtain ⟨C,M,hC,hcomp⟩ := ht
  obtain ⟨B,hB,hb⟩ := h.mass (1/32) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (32 * (B+C))
  obtain ⟨m,hm,hs⟩ := hr (max M N)
  have hn := hN.trans_le (Nat.cast_le.mpr ((le_max_right M N).trans hm))
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hn)
  obtain ⟨s,he⟩ := hcomp m ((le_max_left M N).trans hm)
  have hu : s ≤ (13/8 - 2*Δ + 1/32) * m + B + C := by
    obtain ⟨i,⟨hi,ho⟩,hi'⟩ := (hs.and_eventually he).exists
    have h₁ := hi'.2 hi
    have h₂ := ho i (Nat.le_add_right i m)
    have h₃ := (abs_le.mp (hb i (i+m) (Nat.le_add_right i m))).2
    unfold Log.excess density at h₁
    rw [Nat.cast_add] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  refine ⟨m,hm',?_⟩
  filter_upwards [he] with i hi
  have h₁ := hi.1
  have h₂ := (abs_le.mp (hb i (i+m) (Nat.le_add_right i m))).1
  unfold Log.excess density at h₁
  rw [Nat.cast_add] at h₁ h₂
  linarith only [hu,hn,h₁,h₂]

private theorem charge_regular (hν : IsFreeBoundaryState betaChi ν) {D : ℝ}
    (hd : ∀ i j : ℕ, i ≤ j → -charge ν j - -charge ν i ≤ D + 7/4 * ((j:ℝ) - i))
    (j : ℕ) :
    Charge.Regular (amplitude ν) (-(7/4)) ((2:ℝ)^(7/4:ℝ) * (2:ℝ)^D) (2^j) := by
  apply (regular_iff_weight (by positivity)).mpr
  rw [mul_assoc]
  refine (weight_le_dyadicWeight (amplitude_pos hν) (amplitude_antitone hν)
    (by norm_num : (0:ℝ) ≤ 7/4) j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpos := (amplitude_pos hν _).trans_le (self_le_dyadicWeight (amplitude ν) (7/4) j)
  apply (Real.logb_le_logb one_lt_two hpos (mul_pos (by positivity) (amplitude_pos hν _))).mp
  rw [← smooth_charge hν, Real.logb_mul (by positivity) (amplitude_pos hν _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)]
  change _ ≤ D + charge ν j
  exact smooth_le_iff.mpr fun i hij => by linarith only [hd i j hij]

theorem complete (h : Magnetic ν S z μ Δ) (hr : Select ν H) (ht : Compare ν initial H) :
    ∃ K : ℝ, 1 ≤ K ∧ Complete ν Fusion.Slope.base K := by
  obtain ⟨m,hm,hs⟩ := block h hr ht
  obtain ⟨D,_,hd⟩ := Log.of_block (u := fun i => -charge ν i) (p := 7/4) hm hs (step h)
  obtain ⟨A,hA,ha⟩ := h.ordinary (p := 3 - Fusion.Slope.base.val)
    (by norm_num [Fusion.Slope.base]) (by change 3 - 7/4 < _; linarith only [h.small])
  refine ⟨max A ((2:ℝ)^(7/4:ℝ) * (2:ℝ)^D),hA.trans (le_max_left ..),fun i => ?_⟩
  exact ⟨Growth.Return.enlarge (ha i) (Threshold.boxSum_pos h.free _) (le_max_left ..),
    Growth.Return.enlarge (charge_regular h.free hd i) (amplitude_pos h.free _) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap
