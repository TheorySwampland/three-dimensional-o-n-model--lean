module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recover
import Mathlib.Tactic.Ring

/-! The last geometric scale that still leaves a buffer of sixty-four
wall radii. The loss in this choice is independent of the initial
radius and the final mesh size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open Displacement.Odd (width)

variable {r N d b : ℕ} {ρ C A K L : ℝ}

private def buffer : ℕ := 64 * 2 * 16^11 * 2

private theorem scale (hr : 0 < r) (hN : buffer * r ≤ N) (d : ℕ) :
    ∃ n : ℕ, let s := width d ^ n * r
             r ≤ s ∧ s ≤ N ∧ 64 * (2 * reach (2*s)) ≤ N ∧ N ≤ buffer * width d * s := by
  have hw : 1 < width d := Displacement.Odd.width_ge d
  have hp : 0 < buffer * r := Nat.mul_pos (by decide) hr
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_div (Nat.cast_pos.mpr hp : (0:ℝ) < _)).mpr (Nat.cast_le.mpr hN))
    (show (1:ℝ) < width d by exact_mod_cast hw)
  have hl : width d ^ n * (buffer*r) ≤ N := by
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp hn
  have hu : N ≤ width d ^ (n+1) * (buffer*r) := by
    exact_mod_cast ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn').le
  have hs : buffer * (width d ^ n * r) ≤ N := by
    rwa [Nat.mul_left_comm]
  refine ⟨n,Nat.le_mul_of_pos_left _ (pow_pos (by omega) _),
    (Nat.le_mul_of_pos_left _ (by decide : 0 < buffer)).trans hs,?_,?_⟩
  · simpa only [buffer,reach,Nat.mul_assoc] using hs
  · exact hu.trans_eq (by rw [pow_succ']; ring)

theorem wall_moment_of_sixth (hc : Costs b C A) (hρ : 0 < ρ) (hL : 0 < L)
    (h : ∀ r n : ℕ, b ≤ r → ∀ X : Observable, Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ width d ^ n * r → prediction X s ≤ K * ((r:ℝ)/s)^ρ) →
      let s := width d ^ n * r
      normMoment (2 * reach (2*s)) 6 (wall (2 * reach (2*s)) X) ≤
        C * (L * ((r:ℝ)/s)^ρ)^6) :
    ∃ D : ℕ, 0 < D ∧ ∃ B > (0:ℝ), ∀ r N : ℕ, b ≤ r → D*r ≤ N →
      ∀ X : Observable, Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ N → prediction X s ≤ K * ((r:ℝ)/s)^ρ) →
      ∃ m : ℕ, r ≤ m ∧ 64*m ≤ N ∧
        normMoment m 6 (wall m X) ≤ B * (((r:ℝ)/N)^ρ)^6 := by
  let W : ℝ := ((buffer * width d : ℕ) : ℝ)
  have hw : 0 < W := Nat.cast_pos.mpr (Nat.mul_pos (by decide)
    (zero_lt_one.trans (show 1 < width d from Displacement.Odd.width_ge d)))
  have hC := hc.pos
  refine ⟨buffer,by decide,C * (L * W^ρ)^6,by positivity,?_⟩
  intro r N hr hN X hX hK hP
  have hr' : 0 < r := by have := hc.lower; omega
  obtain ⟨n,hs,hs',hm,hm'⟩ := scale hr' hN d
  let s := width d ^ n * r
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr'.trans_le hs)
  have hN₀ : 0 < (N:ℝ) := hs₀.trans_le (Nat.cast_le.mpr hs')
  have hw' : (N:ℝ) ≤ W * s := by
    unfold W s
    exact_mod_cast hm'
  have ht : ((r:ℝ)/s)^ρ ≤ W^ρ * ((r:ℝ)/N)^ρ := by
    rw [← Real.mul_rpow hw.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ.le
    rw [← mul_div_assoc,div_le_div_iff₀ hs₀ hN₀]
    exact (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg r)).trans_eq (by ring)
  have hreach : 2*s ≤ reach (2*s) := reach_le _
  refine ⟨2 * reach (2*s),hs.trans (by unfold s at *; omega),hm,
    (h r n hr X hX hK (fun j hj hj' => hP j hj (hj'.trans hs'))).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hL.le) 6) hC.le).trans_eq ?_
  rw [← mul_assoc L,mul_pow _ _ 6,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
