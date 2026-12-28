module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Circle

/-! Refining the angular mesh once adds exactly two conditional
informations. Each has a positive base length, although their sum
can be written as the difference of two touching measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop


variable {S : Finset Sweep.Site → ℝ} {d R r u : ℝ} {n : ℕ}

def first (S : Finset Sweep.Site → ℝ) (d r u : ℝ) :=
  charge S d r (u/2) (u/2) u

def second (S : Finset Sweep.Site → ℝ) (d r u : ℝ) :=
  charge S d r (u/2) (u/2) (u/2)

def tangent (S : Finset Sweep.Site → ℝ) (d r u : ℝ) :=
  charge S d r u 0 u

theorem pair_eq (S : Finset Sweep.Site → ℝ) (h : Gap d r)
    (hu : 0 ≤ u) (hv : 2*u ≤ π + π/2) :
    first S d r u + second S d r u =
      3 * entropy S d r u - 2 * entropy S d r (u/2) - entropy S d r (2*u) := by
  have hm := div_nonneg hu zero_le_two
  rw [first, second, charge_eq S h hm hm hu (by linarith only [hv]),
    charge_eq S h hm hm hm (by linarith only [hu,hv]), add_halves,
    show u/2 + u = u + u/2 by ring, show u+u = 2*u by ring]
  ring

theorem pair_tangent (S : Finset Sweep.Site → ℝ) (h : Gap d r)
    (hu : 0 ≤ u) (hv : 2*u ≤ π + π/2) :
    first S d r u + second S d r u =
      tangent S d r u - tangent S d r (u/2) := by
  have hm := div_nonneg hu zero_le_two
  rw [pair_eq S h hu hv, tangent, tangent, charge_eq S h hu le_rfl hu (by linarith only [hv]),
    charge_eq S h hm le_rfl hm (by linarith only [hu,hv]), add_zero, zero_add, add_zero, zero_add,
    add_halves, show u+u = 2*u by ring]
  ring

theorem half_angle (n : ℕ) : Loop.arc (2*n) = Loop.arc n / 2 := by
  simp only [Loop.arc, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_div]
  congr 1
  ring

theorem angle_small (hn : 0 < n) : 2 * Loop.arc n ≤ π + π/2 := by
  have hu := le_mul_of_one_le_left (angle_pos hn).le
    (show (1:ℝ) ≤ n from Nat.one_le_cast.mpr hn)
  rw [width hn,angleWidth] at hu
  linarith only [hu,pi_pos]

theorem step (S : Finset Sweep.Site → ℝ) (h : Gap (R+r) r) (hn : 0 < n) :
    let u := Loop.arc n
    value S R r n - value S R r (2*n) =
      16 * n * (first S (R+r) r u + second S (R+r) r u) := by
  dsimp only
  rw [pair_eq S h (angle_pos hn).le (angle_small hn),value,value,half_angle,
    Nat.cast_mul,Nat.cast_ofNat,show 2 * (Loop.arc n / 2) = Loop.arc n by ring]
  ring

theorem step_tangent (S : Finset Sweep.Site → ℝ) (h : Gap (R+r) r) (hn : 0 < n) :
    let u := Loop.arc n
    value S R r n - value S R r (2*n) =
      16 * n * (tangent S (R+r) r u - tangent S (R+r) r (u/2)) := by
  rw [step S h hn, pair_tangent S h (angle_pos hn).le (angle_small hn)]

theorem step_le (hs : Submodular S) (h : Gap (R+r) r) (hn : 0 < n) :
    value S R r (2*n) ≤ value S R r n := by
  rw [← sub_nonneg, step S h hn]
  exact mul_nonneg (by positivity) (add_nonneg (charge_nonneg hs ..) (charge_nonneg hs ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice
end
