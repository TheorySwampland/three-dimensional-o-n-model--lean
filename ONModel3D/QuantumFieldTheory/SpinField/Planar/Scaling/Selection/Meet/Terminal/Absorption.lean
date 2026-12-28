module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Localization
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cubic cutoff absorbs the volume price of the input test
uniformly over all terminal depths. The offset of two comes from
the trivial initial partition and from taking the previous cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reading.Orbit

variable {B c C : ℝ} {n j m H : ℕ}

def Pays (B c : ℝ) (H : ℕ) : Prop := 2 ≤ H ∧ B + 3*c ≤ (c/2)*H

theorem pays (B : ℝ) (hc : 0 < c) : ∃ H, Pays B c H := by
  obtain ⟨H,hH⟩ := exists_nat_gt ((B + 3*c)/(c/2))
  refine ⟨max 2 H,le_max_left _ _,?_⟩
  rw [mul_comm (c/2),← div_le_iff₀ (by positivity)]
  exact hH.le.trans (Nat.cast_le.mpr (le_max_right _ _))

theorem Pays.before (h : Pays B c H) (hj : cutoff H n < j) : n+3 ≤ j := by
  have he : n+1 ≤ (n+1)^3 := le_self_pow₀ (Nat.succ_pos _) (by decide)
  have hu : 2*(n+1) ≤ cutoff H n := Nat.mul_le_mul h.1 he
  omega

theorem Pays.exp (h : Pays B c H) (hc : 0 < c)
    (hm : m ≤ n+1) (hj : cutoff H n < j+2) :
    Real.exp (-(c*((j:ℝ)-m))) * Real.exp (B*(n+1:ℝ)^3) ≤ Real.exp (-c/2)^(j+2) := by
  have hl : (m:ℝ)+2 ≤ 3*(n+1:ℝ)^3 := by
    have he : (n:ℝ)+1 ≤ (n+1:ℝ)^3 := le_self_pow₀ (by simp) (by decide)
    have hh : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hm
    linarith only [he,hh,Nat.cast_nonneg (α := ℝ) n]
  have hu : (B + 3*c)*(n+1:ℝ)^3 ≤ (c/2)*((j:ℝ)+2) := by
    refine (mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ (n+1:ℝ)^3)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hj.le
  rw [← Real.exp_add,← Real.exp_mul_natCast,Real.exp_le_exp]
  push_cast
  linarith only [hu,mul_le_mul_of_nonneg_left hl hc.le]

theorem Pays.absorb (h : Pays B c H) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : m ≤ n+1) (hj : cutoff H n < j+2) {x : ℝ} (hx : 0 ≤ x) :
    C * (1+(j:ℝ)) * Real.exp (-(c*((j:ℝ)-m))) * (Real.exp (B*(n+1:ℝ)^3) * x) ≤
      C * (((j+2:ℕ):ℝ)+1) * Real.exp (-c/2)^(j+2) * x := by
  rw [← mul_assoc, mul_assoc (C * _)]
  apply mul_le_mul_of_nonneg_right _ hx
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC) (h.exp hc hm hj)
    (by positivity) (by positivity)
  push_cast
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
