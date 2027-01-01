module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Radix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Regroup
import Mathlib.Tactic.Ring

/-! Reserve linear padding inside an exponentially growing descendant box. The same reserve handles the hole and the exterior cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Trace (window Buffered)
open Selection.Return.Local.Digit.Hole (radius ancestor ancestor_index width_radius)
open scoped Classical

variable {m n d k H N t : ℕ} {u x : Site}

def pad (k n : ℕ) := 4*((n+1)*k)

def wider (m k n t : ℕ) := (width m)^n*t + pad k n

def narrower (m k n t : ℕ) := (width m)^n*t - pad k n

theorem pad_step (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : d ≤ (n+1)*k) :
    d * width m + pad k (n+1) + m ≤ pad k n * width m := by
  let z := (n+1)*k
  have hz : 1 ≤ z := Nat.mul_pos (Nat.succ_pos _) hk
  have h₁ : k ≤ z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₂ : 8 + m ≤ 3 * width m := by unfold width; omega
  have h₃ := Nat.mul_le_mul_left z h₂
  have h₄ := Nat.mul_le_mul_right (width m) (show d ≤ z from hd)
  have h₅ : m ≤ z*m := Nat.le_mul_of_pos_left _ hz
  have h₆ : pad k (n+1) ≤ 8*z := by
    change 4*((n+1+1)*k) ≤ _
    rw [Nat.succ_mul (n+1) k]
    change 4*(z+k) ≤ _
    omega
  rw [mul_add,mul_left_comm] at h₃
  change _ ≤ 4*z * width m
  rw [mul_assoc]
  omega

theorem pad_le (hm : 1 ≤ m) (hk : 1 ≤ k) (n : ℕ) :
    pad k n ≤ (width m)^n * (4*k) := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    have ht := pad_step hm hk (d := 0) (n := n) (Nat.zero_le _)
    refine le_trans (by omega : pad k (n+1) ≤ pad k n * width m)
      ((Nat.mul_le_mul_right (width m) ih).trans_eq ?_)
    rw [pow_succ]
    ring

theorem wider_step (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : d ≤ (n+1)*k) (t : ℕ) :
    wider m k (n+1) t ≤ combine (wider m k n t - d) m := by
  have hh : d ≤ wider m k n t := by unfold wider pad; omega
  have hi := pad_step hm hk hd
  simp only [wider,combine,pow_succ,Nat.sub_mul,add_mul,mul_right_comm ((width m)^n) (width m) t]
  omega

theorem narrower_step (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : d ≤ (n+1)*k)
    (ht : 4*k ≤ t) : combine (narrower m k n t + d) m ≤ narrower m k (n+1) t := by
  have hh := (pad_le hm hk n).trans (Nat.mul_le_mul_left _ ht)
  have hi := pad_step hm hk hd
  have h₁ := Nat.mul_le_mul_right (width m) hh
  simp only [narrower,combine,pow_succ,add_mul,Nat.sub_mul,mul_right_comm ((width m)^n) (width m) t]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
