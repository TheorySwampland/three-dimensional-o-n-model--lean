module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Band.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the last pair of coefficients on the entire covered range of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

def fee (K : ℝ) := K + 2*(16*K) + 2*slopeCost K

theorem choose (h : s ∈ Icc (small m) (base j)) (hm : j ≤ m) :
    ∃ n ∈ Icc j m, s ∈ Icc (small n) (base n) := by
  let n := Nat.findGreatest (fun n => s ≤ base n) m
  have hl : j ≤ n := Nat.le_findGreatest hm h.2
  have hu : n ≤ m := Nat.findGreatest_le m
  refine ⟨n,⟨hl,hu⟩,?_,Nat.findGreatest_spec (P := fun i => s ≤ base i) hm h.2⟩
  rcases hu.eq_or_lt with he|he
  · rw [he]; exact h.1
  have hi : ¬s ≤ base (n+1) :=
    Nat.findGreatest_is_greatest (P := fun i => s ≤ base i) (Nat.lt_succ_self n) he
  exact (overlap n (right_mem_Icc.mpr (half_le_self (base_pos _).le))).1.1.trans (not_le.mp hi).le

theorem windows {a b : ℕ → ℝ} (hK : 0 < K) (hm : j ≤ m)
    (h : ∀ n ∈ Icc j m, Fits f K n (a n) (b n)) (hs : s ∈ Icc (small m) (base j)) :
    |f s-(a m+b m*s)| ≤ fee K * (2^160:ℝ)^(7/4:ℝ)*s^(7/4:ℝ) := by
  have hp := (small_pos m).trans_le hs.1
  obtain ⟨n,hn,hn'⟩ := choose hs hm
  obtain ⟨ha,hb⟩ := total hK h hn
  have hi := h n hn s hn'
  have he : |(b m-b n)*s| ≤ 2*slopeCost K*error n := by
    rw [abs_mul,abs_of_pos hp,error_eq,← mul_assoc (2*slopeCost K)]
    exact mul_le_mul hb hn'.2 hp.le ((abs_nonneg _).trans hb)
  have hc : error n = base n ^ (7/4:ℝ) := by
    unfold error base
    rw [← Real.rpow_natCast,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    push_cast
    ring
  have hw : base n ≤ 2^160*s := by
    calc
      base n = 2^160*small n := by
        rw [small,pow_add,mul_comm (2^160:ℝ),mul_assoc,← mul_pow]
        norm_num [base]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn'.1 (by positivity)
  have hf : 0 < fee K := by unfold fee slopeCost; positivity
  refine le_trans (b := fee K * error n) ?_ ?_
  · unfold fee
    rw [abs_le] at hi ha he ⊢
    constructor <;> linarith only [hi.1,hi.2,ha.1,ha.2,he.1,he.2]
  rw [hc,mul_assoc,← Real.mul_rpow (by positivity : (0:ℝ) ≤ 2^160) hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (base_pos n).le hw (by norm_num)) hf.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band
end
