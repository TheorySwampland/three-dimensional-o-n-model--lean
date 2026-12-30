module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import UniqueCFT.Entropy.Pulse.Net
import Mathlib.Analysis.Real.Sqrt

/-! The magnetic action of reflection in any circle of the time-zero
plane. The particular circle passing through the equator of the source
sphere exchanges the upper half plane with the hemisphere disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set QFTInfra.Foundation
open Planar.Recovery.Plane (space halfSpace future past recordSpace vacuum)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {Q : FieldLaw 2} {Δ : ℝ} {s : ℝ}

theorem shiftKeeps (hc : Stress.ConformalLaw Q Δ) (w : ℂ) : Keeps Q (moveEquiv (planeLift w)) :=
  move_keeps hc rfl

variable (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)

def similarity (w : ℂ) (hs : 0 < s) : Motion (space Q) :=
  (scale_keeps hd hs).motion.trans (shiftKeeps hc w).motion

theorem similarity_apply (w : ℂ) (hs : 0 < s) (x : space Q) :
    similarity hd hc w hs x = (shiftKeeps hc w).act ((scale_keeps hd hs).act x) := rfl

theorem similarity_symm (w : ℂ) (hs : 0 < s) (x : space Q) :
    (similarity hd hc w hs).symm x = (scale_keeps hd hs).symm.act ((shiftKeeps hc w).symm.act x) := by
  rw [LinearIsometryEquiv.symm_apply_eq,similarity_apply,Keeps.act_symm,Keeps.act_symm]

/-- Reflection in a circle, implemented on the common magnetic record. -/
def lawCircle (w : ℂ) (hs : 0 < s) : Motion (space Q) :=
  let u := similarity hd hc w hs
  (u.symm.trans (kelvinChange hc hm).act).trans u

theorem lawCircle_apply (w : ℂ) (hs : 0 < s) (x : space Q) :
    lawCircle hd hc hm w hs x = (shiftKeeps hc w).act ((scale_keeps hd hs).act
      ((kelvinChange hc hm).act ((scale_keeps hd hs).symm.act ((shiftKeeps hc w).symm.act x)))) := by
  change similarity hd hc w hs ((kelvinChange hc hm).act ((similarity hd hc w hs).symm x)) = _
  rw [similarity_symm,similarity_apply]

theorem lawCircle_twice (w : ℂ) (hs : 0 < s) (x : space Q) :
    lawCircle hd hc hm w hs (lawCircle hd hc hm w hs x) = x := by
  let u := similarity hd hc w hs
  let k := kelvinChange hc hm
  change u (k.act (u.symm (u (k.act (u.symm x))))) = x
  rw [u.symm_apply_apply,k.act_twice,u.apply_symm_apply]

theorem lawCircle_vacuum (w : ℂ) (hs : 0 < s) :
    lawCircle hd hc hm w hs (vacuum Q) = vacuum Q := by
  rw [lawCircle_apply,Keeps.act_vacuum,Keeps.act_vacuum,Change.act_vacuum,
    Keeps.act_vacuum,Keeps.act_vacuum]

def pole (r : ℝ) : ℂ := ⟨0,-r⟩

theorem circle_pos {r : ℝ} (hr : 0 < r) : 0 < Real.sqrt 2 * r :=
  mul_pos (Real.sqrt_pos.mpr two_pos) hr

/-- The action carrying the half plane to a disk. -/
def toDisk {r : ℝ} (hr : 0 < r) : Motion (space Q) :=
  lawCircle hd hc hm (pole r) (circle_pos hr)

/-- Physical implementation, with the action on every magnetic vector. -/
def Covers {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ {r : ℝ} (hr : 0 < r), ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    conjugate u (G.net.cut 0) = planeNet G.net (Metric.ball 0 r) ∧
    ∀ x, u (j x) = j (toDisk hd hc hm hr x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
