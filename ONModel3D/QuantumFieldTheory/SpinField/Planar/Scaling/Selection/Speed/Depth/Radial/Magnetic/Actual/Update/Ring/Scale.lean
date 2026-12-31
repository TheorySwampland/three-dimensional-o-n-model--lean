module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Room
import Mathlib.Tactic.Positivity

/-! Use a fixed number of geometrically spaced annuli. After enlarging
the test and energy supports by the retained layer radius there is
still room for a complete separation estimate at each annulus. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Critical.Cut (box_subset)

def radius (r i : ℕ) := 8^i*r

def cover (d r : ℕ) := 16*radius r d

def mark (m r i : ℕ) (v : Site) :=
  v ∈ box (combine (8*radius r i) m) ∧ v ∉ box (combine (radius r i) m)

variable {m r i j d N : ℕ} {v : Site}

theorem combine_mono (m : ℕ) (h : i ≤ j) : combine i m ≤ combine j m :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem combine_add (m : ℕ) (h : i+r ≤ j) : combine i m+r ≤ combine j m := by
  have he := Nat.mul_le_mul_right (width m) h
  rw [add_mul] at he
  have hr := Nat.le_mul_of_pos_right r (width_pos m)
  unfold combine
  omega

theorem radius_mono (r : ℕ) (h : i ≤ j) : radius r i ≤ radius r j :=
  Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) h)

theorem radius_le (r i : ℕ) : r ≤ radius r i :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem disjoint (hi : mark m r i v) (hj : mark m r j v) : i = j := by
  have h {i j : ℕ} (ha : mark m r i v) (hb : mark m r j v) (hij : i < j) : False := by
    have he : 8*radius r i ≤ radius r j := by
      rw [show 8*radius r i = radius r (i+1) by rw [radius,radius,pow_succ',mul_assoc]]
      exact radius_mono _ hij
    exact hb.2 (box_subset (combine_mono m he) ha.1)
  exact le_antisymm (le_of_not_gt (h hj hi)) (le_of_not_gt (h hi hj))

theorem guard (hr : 16 ≤ r) (hi : i ≤ d) (hN : cover d r ≤ N) :
    let a := radius r i
    r ≤ a ∧ 2*(2*a)+32 ≤ 7*a ∧ 7*a ≤ N ∧ 16*a ≤ N := by
  have hb := Nat.mul_le_mul_left 16 (radius_mono r hi)
  have he := radius_le r i
  unfold cover at hN
  dsimp only
  omega

theorem inside (m : ℕ) (hi : 0 < i) (ha : 16*i ≤ N) :
    combine i m ≤ 3*combine N m/4 := by
  have h₁ := Nat.mul_le_mul_right (width m) ha
  rw [mul_assoc] at h₁
  have h₂ := Nat.le_mul_of_pos_left (width m) (by omega : 0 < i)
  unfold combine
  unfold width at h₁ h₂ ⊢
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
