module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import Mathlib.Tactic.Ring

/-! The polar conjugations of concentric double cones are obtained by
composing the inversion of the unit disk with a dilation by the squared
radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Metric Real
open QFTInfra.Foundation
open Disk (cone double double_standard)
open Rigid.Special.Axis.Margin (wedgeCoordinates)
open Rigid.Special.Axis.Dilation (Space Speed core)
open Thermal.Dose.Transport.Physical (disk scaling disk_dilate disk_standard inversion mirror_transport
  Heats heats)
open UniqueCFT.Geometry.Pulse (position time)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {N : Set ℂ → VonNeumannAlgebra H} {U : Subgroup (Motion H)}

/-- Identify the cone in test coordinates with the radial double cone. -/
theorem double_disk (G : Ground H) (s : ℝ) : double G s = disk G s := by
  rw [double,disk]
  refine congrArg G.net.alg ?_
  ext p
  obtain ⟨x,rfl⟩ := wedgeCoordinates.surjective p
  change x ∈ wedgeCoordinates ⁻¹' (wedgeCoordinates '' cone s) ↔ _
  rw [Disk.image_preimage]
  change |x 0| + ‖Projection.Inversion.plane x‖ < s ↔
    ‖position (wedgeCoordinates x)‖ + |time (wedgeCoordinates x)| < s
  have h : ‖position (wedgeCoordinates x)‖ = ‖Projection.Inversion.plane x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [position_eq, Complex.sq_norm, Complex.normSq_mk, Disk.plane_square]
    ring
  rw [h,time_eq,add_comm]

/-- A dilation relates the mirrors at unit radius and at a positive radius. -/
theorem mirror_radius (S : Space G T V) (h : Speed G T) {s : ℝ} (hs : 0 < s) (x : H) :
    (mirror (double_standard G hs)).act x = scaling h (2 * log s) ((inversion h).act x) := by
  have hc : scaling h (log s) G.vacuum = G.vacuum := unitary_vacuum _ _ _
  have he := mirror_transport (disk_standard h one_pos) (double_standard G hs) hc
    (by rw [disk_dilate h S, mul_one, exp_log hs, double_disk]) (scaling h (-log s) x)
  rw [Heats.dilate_add,add_neg_cancel,(scaling h).zero] at he
  change _ = scaling h (log s) ((inversion h).act (scaling h (-log s) x)) at he
  have hf := (heats h S).flip (-log s) ((inversion h).act x)
  rw [(inversion h).twice,neg_neg] at hf
  rw [hf,Heats.dilate_add,← two_mul] at he
  exact he

/-- The inversion and the scaling act on the concentric double cones and
on spacetime as required for the magnetic lifts. -/
theorem centred_of_concentric (S : Space G T V) (h : Speed G T)
    (hc : Concentric N U (inversion h) (scaling h)) (he : ∀ s, N (ball 0 s) = disk G s) :
    Centred G (inversion h) (scaling h) where
  act := modularConjugation_vacuum _ _
  fixed t := unitary_vacuum _ _ t
  dilate := (h.dilates S).image
  disk s hs := by
    have hh := hc.centred (log s)
    rw [exp_neg,exp_log hs,he,he,← double_disk,← double_disk] at hh
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
