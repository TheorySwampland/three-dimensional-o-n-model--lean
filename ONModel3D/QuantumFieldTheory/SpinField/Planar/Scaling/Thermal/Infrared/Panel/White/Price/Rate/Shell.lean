module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Shell
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite inverse-power sum up to the mother-cell diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset StatisticalMechanics PhaseDiagram.Decay.Radial
open scoped BigOperators

def shellConstant (s : ℝ) : ℝ := 1 + 125 * (2:ℝ)^(3-s) / ((2:ℝ)^(3-s)-1)

theorem shellConstant_one {s : ℝ} (hs : s < 3) : 1 ≤ shellConstant s := by
  have h : 1 < (2 : ℝ) ^ (3-s) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs)
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr h.le))

theorem finite_radial_sum (S : Finset Site) {H : ℕ} (hH : 1 ≤ H)
    (hS : ∀ p ∈ S, rad p ≤ H) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 3) :
    (∑ p ∈ S, (1 + (rad p : ℝ)) ^ (-s)) ≤ shellConstant s * (H : ℝ) ^ (3-s) := by
  let f (p : Site) := (1 + (rad p : ℝ)) ^ (-s)
  let n := Nat.log 2 H
  let a := (2 : ℝ) ^ (3-s)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs')
  have hH' : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hN : (2 : ℝ)^n ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
  have hf (p : Site) : 0 ≤ f p := Real.rpow_nonneg (by positivity) _
  have hterm (k : ℕ) : (∑ p ∈ shell k, f p) ≤ 125 * a^k := by
    calc
      _ ≤ ∑ _p ∈ shell k, ((2 : ℝ)^k)^(-s) := by
        refine sum_le_sum fun p hp => Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr hs)
        have h₁ : (2 : ℝ)^k ≤ rad p := by exact_mod_cast (mem_shell.mp hp).1
        linarith
      _ ≤ (125 * 8^k) * ((2 : ℝ)^k)^(-s) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_shell k) (by positivity)
      _ = _ := by
        rw [show (8 : ℝ) = (2 : ℝ)^3 by norm_num, ← pow_mul, mul_comm (3:ℕ),
          ← Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num),
          mul_assoc 125, ← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
        congr 2
        push_cast
        ring
  have hsum : (∑ k ∈ range (n+1), a^k) ≤
      a / (a-1) * (H : ℝ)^(3-s) := by
    have hu : a^n ≤ (H : ℝ)^(3-s) := by
      rw [show a^n = ((2:ℝ)^n)^(3-s) by
        dsimp [a]; rw [← Real.rpow_mul_natCast (by norm_num), mul_comm,
          Real.rpow_natCast_mul (by norm_num)]]
      exact Real.rpow_le_rpow (by positivity) hN (sub_nonneg.mpr hs'.le)
    have hn := geom_sum_mul a (n+1)
    rw [pow_succ] at hn
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ha), hn]
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans ha.le)]
  have hnz : (∑ p ∈ S.filter (· ≠ 0), f p) ≤ 125 * (∑ k ∈ range (n+1), a^k) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ (range (n+1)).biUnion shell, f p := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hf p
        have hn := mem_filter.mp hp
        exact mem_biUnion.mpr ⟨Nat.log 2 (rad p),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS p hn.1))),
          mem_shell_log hn.2⟩
      _ = ∑ k ∈ range (n+1), ∑ p ∈ shell k, f p :=
        sum_biUnion (fun i _ j _ hij =>
          disjoint_left.mpr fun _ hi hj => hij ((log_shell hi).symm.trans (log_shell hj)))
      _ ≤ _ := sum_le_sum fun k _ => hterm k
  have hz : (∑ p ∈ S.filter (fun p => ¬p ≠ 0), f p) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ ({0} : Finset Site), f p := by
        exact sum_le_sum_of_subset_of_nonneg (fun p hp =>
          mem_singleton.mpr (not_not.mp (mem_filter.mp hp).2)) (fun p _ _ => hf p)
      _ = _ := by simp [f]
  change (∑ p ∈ S, f p) ≤ _
  rw [← sum_filter_add_sum_filter_not S (· ≠ 0)]
  refine (add_le_add (hnz.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))) hz).trans ?_
  have hP : 1 ≤ (H : ℝ)^(3-s) := Real.one_le_rpow hH' (sub_nonneg.mpr hs'.le)
  unfold shellConstant
  change 125 * (a / (a-1) * (H : ℝ)^(3-s)) + 1 ≤ (1+125*a/(a-1)) * (H : ℝ)^(3-s)
  nlinarith only [hP, mul_div_assoc (125:ℝ) a (a-1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
