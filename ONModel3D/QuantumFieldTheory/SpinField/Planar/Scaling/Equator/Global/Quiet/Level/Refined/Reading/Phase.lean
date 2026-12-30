module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Symmetrize a finite chart reading on the rotations in half-step
increments. This is a finite sum, with no integrability or group
regularity required of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

def roll (s : ℝ) (E : Set ℂ) := rotation (Circle.exp (-s)) ⁻¹' E
def angle (n i : ℕ) := (i:ℝ)*(Loop.arc n/2)

def average (n : ℕ) (f : Set ℂ → ℝ) (E : Set ℂ) :=
  (∑ i ∈ Finset.range (32*n), f (roll (angle n i) E)) / (32*(n:ℝ))

theorem roll_zero (E : Set ℂ) : roll 0 E = E := by
  ext z
  simp [roll]

theorem roll_roll (s t : ℝ) (E : Set ℂ) : roll s (roll t E) = roll (s+t) E := by
  ext z
  simp only [roll,mem_preimage,rotation_apply,← mul_assoc,← Circle.coe_mul,← Circle.exp_add,
    show -t + -s = -(s+t) by ring]

theorem roll_full (E : Set ℂ) : roll (2*π) E = E := by
  ext z
  simp [roll,Circle.exp_neg,Circle.exp_two_pi]

theorem roll_arc (s a b κ : ℝ) : roll s (arc a b κ) = arc (a+s) (b+s) κ := by
  rw [roll,Cell.preimage_arc,sub_neg_eq_add,sub_neg_eq_add]

theorem angle_zero (n : ℕ) : angle n 0 = 0 := by simp [angle]

theorem angle_succ (n i : ℕ) : angle n (i+1) = angle n i + Loop.arc n/2 := by
  rw [angle,angle,Nat.cast_succ,add_mul,one_mul]

theorem angle_multiple (hn : 0 < n) (i : ℕ) :
    angle n (i*n) = i * angleWidth / 2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [angle,Loop.arc,angleWidth,Nat.cast_mul]
  field_simp

theorem angle_full (hn : 0 < n) : angle n (32*n) = 2*π := by
  rw [angle_multiple hn,angleWidth]
  push_cast
  ring

theorem average_step (hn : 0 < n) (f : Set ℂ → ℝ) (E : Set ℂ) :
    average n f (roll (Loop.arc n/2) E) = average n f E := by
  have he := Finset.sum_range_sub (fun i => f (roll (angle n i) E)) (32*n)
  rw [Finset.sum_sub_distrib,angle_full hn,roll_full,angle_zero,roll_zero,sub_self] at he
  simp only [average,roll_roll,← angle_succ]
  exact congrArg (fun r : ℝ => r/(32*(n:ℝ))) (sub_eq_zero.mp he)

theorem average_angle (hn : 0 < n) (f : Set ℂ → ℝ) (E : Set ℂ) (i : ℕ) :
    average n f (roll (angle n i) E) = average n f E := by
  induction i with
  | zero => rw [angle_zero,roll_zero]
  | succ i ih => rw [angle_succ,add_comm,← roll_roll,average_step hn,ih]

theorem average_sub (hn : 0 < n) (f : Set ℂ → ℝ) (E : Set ℂ) (i j : ℕ) :
    average n f (roll (angle n i - angle n j) E) = average n f E := by
  rw [← average_angle hn f _ j,roll_roll,show angle n j+(angle n i-angle n j) = angle n i
    by ring,average_angle hn]

theorem average_arc (hn : 0 < n) {i j : ℕ} (ha : a = angle n i - angle n j)
    (f : Set ℂ → ℝ) (b κ : ℝ) :
    average n f (arc a b κ) = average n f (arc 0 (b-a) κ) := by
  rw [← average_sub hn f (arc 0 (b-a) κ) i j,roll_arc,← ha,zero_add,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
