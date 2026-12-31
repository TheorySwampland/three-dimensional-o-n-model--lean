module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Radius
import Mathlib.Tactic.Linarith

/-! Slice the actual finite sum by half-open physical annuli.
The slicing respects cubic symmetry. Outside each slice the
weight vanishes, so the ambient finite box can be replaced
by the annulus used for the local two-wall estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Stress.Fixed.Construction.Mesh.Grid.Cube (sites direction_unit)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation signedPermutation_isometry)

variable {F : Frame} {r d u v L A K p : ℝ} {n : ℕ} {W X : Site → ℝ}

structure RadialWindow (F : Frame) (n : ℕ) (r d : ℝ) (W : Site → ℝ) : Prop where
  support : ∀ z, W z ≠ 0 → z ∈ box n ∧ ‖F.position z‖ ∈ Ioc r d
  bound : ∀ z, |W z| ≤ 1
  cubic : ∀ (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (z : Site), W (sites p a z) = W z

def sliceWeight (F : Frame) (W : Site → ℝ) (u v : ℝ) (z : Site) :=
  if ‖F.position z‖ ∈ Ioc u v then W z else 0

def partialRing (F : Frame) (n : ℕ) (W X : Site → ℝ) (i : Fin 3) (r : ℝ) :=
  ∑ z ∈ box n, if r < ‖F.position z‖ then F.ringMoment W i z * X z else 0

theorem position_sites (F : Frame) (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (z : Site) :
    ‖F.position (sites p a z)‖ = ‖F.position z‖ := by
  have hz : sites p a 0 = 0 := by
    funext i
    change Stress.direction (a i) * (0:ℤ) = 0
    rw [mul_zero]
  have h := (signedPermutation_isometry p _ (direction_unit a)).dist_eq z 0
  change dist (sites p a z) (sites p a 0) = dist z 0 at h
  rw [hz,dist_zero_right,dist_zero_right] at h
  rw [position_norm,position_norm,h]

theorem RadialWindow.slice (h : F.RadialWindow n r d W) (hv : v ≤ 2*u) :
    F.Radial u (F.sliceWeight W u v) := by
  constructor
  · intro z hz
    unfold sliceWeight at hz
    split at hz
    · rename_i hh
      exact ⟨hh.1.le,hh.2.trans hv⟩
    · contradiction
  · intro z
    unfold sliceWeight
    split
    · exact h.bound z
    · simp
  · intro p a z
    rw [sliceWeight,sliceWeight,position_sites,h.cubic]

theorem partialRing_sub (F : Frame) (n : ℕ) (W X : Site → ℝ) (i : Fin 3) (huv : u ≤ v) :
    F.partialRing n W X i u - F.partialRing n W X i v =
      ∑ z ∈ box n, F.ringMoment (F.sliceWeight W u v) i z * X z := by
  rw [partialRing,partialRing,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : u < ‖F.position z‖
  · rcases le_or_gt ‖F.position z‖ v with h₀ | h₀
    · simp [ringMoment,sliceWeight,h,h₀,not_lt.mpr h₀]
    · simp [ringMoment,sliceWeight,h,h₀,not_le.mpr h₀]
  · simp [ringMoment,sliceWeight,h,not_lt.mpr ((not_lt.mp h).trans huv)]

theorem RadialWindow.partial (h : F.RadialWindow n r d W) (X : Site → ℝ) (i : Fin 3)
    (hu : 128 ≤ u*exp F.t) (huv : u ≤ v) (hv : v ≤ 2*u) :
    F.partialRing n W X i u - F.partialRing n W X i v =
      ∑ z ∈ Count.annulus (Count.inner (exp F.t) u),
        F.ringMoment (F.sliceWeight W u v) i z * X z := by
  rw [partialRing_sub _ _ _ _ _ huv]
  let Y z := F.ringMoment (F.sliceWeight W u v) i z * X z
  let s := Count.annulus (Count.inner (exp F.t) u)
  have hs : ∀ z ∉ s, Y z = 0 := by
    intro z hz
    have he : F.sliceWeight W u v z = 0 :=
      by_contra fun he => hz (annulus_of_radius hu ((h.slice hv).support _ he))
    simp only [Y,ringMoment,he,zero_mul]
  have hb : ∀ z ∉ box n, Y z = 0 := by
    intro z hz
    have he : W z = 0 := by_contra fun he => hz (h.support z he).1
    simp [Y,ringMoment,sliceWeight,he]
  exact (Finset.sum_subset (Finset.subset_union_left (s₁ := box n) (s₂ := s))
    (fun z _ hz => hb z hz)).trans
    (Finset.sum_subset Finset.subset_union_right (fun z _ hz => hs z hz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
