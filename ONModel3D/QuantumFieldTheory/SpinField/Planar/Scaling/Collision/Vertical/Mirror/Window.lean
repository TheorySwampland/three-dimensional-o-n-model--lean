module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General

/-! The middle reflection preserves translated lattice cubes whenever
their center indices match. It also preserves the radial function used
in the shell weight, including at a sampled endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian.Harmonic.Spatial (index point)
open Replica.Free (mirrorDose mirrorDose_apply)
open Lower (wall zone zoneAt window)
open Cloud (Stage spot)
open Pole (tip)

private theorem flip_mem_cube {n : ℕ} {x y : Point 2} (he : flip n (index n x) = index n y)
    (r : ℝ) (l : Site) : flip n l ∈ Ring.cube n x r ↔ l ∈ Ring.cube n y r := by
  have hi : Isometry (flip n) := by
    rw [flip, ← Normal.axis_mirror]
    exact Normal.mirror_isometry _ _
  rw [Ring.mem_cube_iff, Ring.mem_cube_iff, Critical.mem_box_norm, Critical.mem_box_norm,
    ← dist_eq_norm, ← dist_eq_norm, ← he, ← hi.dist_eq (flip n l) (index n x), flip_flip]

theorem mirror_spot (a : Stage) : mirrorDose 0 (middle a.2) (spot 0 a) = spot tip a := by
  refine Finsupp.ext fun l => ?_
  rw [mirrorDose_apply]
  change Cloud.cube a.2 0 a.1 (flip a.2 l) = Cloud.cube a.2 tip a.1 l
  simp only [Cloud.cube_apply, flip_mem_cube (flip_index_zero a.2), Ring.cube_card_box]

theorem mirror_power_at (Γ : Ring.Gauge) (x : Point 2) :
    Γ.kernel 0 ((wall (1/2)).mirror x) = Γ.kernel tip x := by
  unfold Ring.Gauge.kernel
  refine congrArg Γ.radial ?_
  unfold Critical.Interaction.radius
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, Pole.tip_coord]
  by_cases hi : i = 0
  · subst i
    rw [Lower.mirror_apply, ite_eq_left rfl]
    ring
  · simp [Ring.Wall.mirror, wall, hi]

theorem mirror_window_at (Γ : Ring.Gauge) {r : ℝ} (hr : Dyadic r) :
    ∀ᶠ n : ℕ in atTop, mirrorDose 0 (middle n) (window (zoneAt Γ r) n) =
      window (shellAt true Γ r) n := by
  filter_upwards [flip_index_ring hr 0] with n hn
  change flip n (index n (zoneAt Γ r).center) = index n (shellAt true Γ r).center at hn
  refine Finsupp.ext fun l => ?_
  rw [mirrorDose_apply]
  change window (zoneAt Γ r) n (flip n l) = _
  have hs : (zoneAt Γ r).shape (point n (flip n l)) =
      (shellAt true Γ r).shape (point n l) := by
    rw [point_flip]
    exact congrArg Inv.inv (mirror_power_at Γ (point n l))
  have hw : (zoneAt Γ r).width = (shellAt true Γ r).width := rfl
  simp only [Lower.window_apply, hs, Ring.Zone.sites, hw, flip_mem_cube hn, Ring.cube_card_box]

theorem mirror_window (Δ : ℝ) {r : ℝ} (hr : Dyadic r) :
    ∀ᶠ n : ℕ in atTop, mirrorDose 0 (middle n) (window (zone Δ r) n) =
      window (ringAt true Δ r) n :=
  mirror_window_at (Ring.homogeneous Δ) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
