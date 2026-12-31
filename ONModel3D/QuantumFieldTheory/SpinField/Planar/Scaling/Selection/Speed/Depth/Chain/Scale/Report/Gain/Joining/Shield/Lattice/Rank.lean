module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Issue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Order stages before colors. A prescribed mask on the current
grade gets the earlier half of its color range. The same range is
used on every generation of the tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Layer (Issue)
open Layer.Issue (source)
open Experiment (Layout)
open scoped Classical

variable {m n R : ℕ} {L : Layout m} {i j : Issue L n}
    {u v : Site} {a b : ℕ}

def serial : Issue L n → ℕ
  | .inl _ => 0
  | .inr (_,none) => 0
  | .inr (_,some i) => i.val+1

theorem serial_le (i : Issue L n) : serial i ≤ n := by
  rcases i with i|⟨z,_|a⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  exact a.isLt

theorem determined (hs : source i = source j) (ha : serial i = serial j) : i = j := by
  rcases i with i|⟨z,_|a⟩ <;> rcases j with j|⟨w,_|b⟩ <;>
    simp_all [source,serial,Fin.val_inj]

def priority (mask : Issue L n → Prop) (i : Issue L n) :=
  2*serial i + if mask i then 0 else 1

def ranks (n R : ℕ) := 2*(n+1)*colors R

def number (R a : ℕ) (u : Site) := a*colors R + color R u

theorem number_lt (R : ℕ) (u : Site) (h : a < b) :
    number R a u < b*colors R := by
  have hh := Nat.mul_le_mul_right (colors R) (show a+1 ≤ b from h)
  rw [Nat.add_mul,one_mul] at hh
  unfold number
  have := color_lt R u
  omega

theorem order (u v : Site) (h : a < b) : number R a u < number R b v :=
  (number_lt R u h).trans_le (Nat.le_add_right _ _)

theorem packed (h : number R a u = number R b v) :
    a = b ∧ color R u = color R v := by
  rcases lt_trichotomy a b with ha|ha|ha
  · exact ((order u v ha).ne h).elim
  · subst b
    exact ⟨rfl,Nat.add_left_cancel h⟩
  exact ((order v u ha).ne h.symm).elim

theorem priority_eq {mask : Issue L n → Prop} (h : priority mask i = priority mask j) :
    serial i = serial j := by
  unfold priority at h
  split_ifs at h <;> omega

theorem bounded (R : ℕ) (mask : Issue L n → Prop) (i : Issue L n) (u : Site) :
    number R (priority mask i) u < ranks n R := by
  apply number_lt
  have hi := serial_le i
  unfold priority
  split <;> omega

theorem rank_count (n : ℕ) (hR : 0 < R) :
    0 < ranks n R ∧ (ranks n R:ℝ) ≤ (2*(n+1:ℝ)*81^3)*(R:ℝ)^3 := by
  unfold ranks colors
  constructor
  · positivity
  have hh : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr hR
  push_cast
  rw [mul_assoc _ ((81:ℝ)^3),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
