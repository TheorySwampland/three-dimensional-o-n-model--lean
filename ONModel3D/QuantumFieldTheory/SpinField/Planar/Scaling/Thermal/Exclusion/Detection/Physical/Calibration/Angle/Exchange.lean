module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Geometry
import Mathlib.Tactic.FinCases

/-! Exchange the time and wall axes without reversing the positive
half-space. Both the square coordinates and the oriented nearest
neighbor bonds transform by this same exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

def axis := Equiv.swap (0 : Fin 3) 2

def exchange (v : Site) : Site := v ∘ axis

theorem twice (v : Site) : exchange (exchange v) = v := by
  funext k
  simp [exchange,axis]

def crossing (b : LatticeBond) : LatticeBond := (exchange b.1,axis b.2)

theorem crossing_twice (b : LatticeBond) : crossing (crossing b) = b := by
  simp [crossing,twice,axis]

theorem crossing_target (b : LatticeBond) : target (crossing b) = exchange (target b) := by
  funext k
  have he : k = axis b.2 ↔ axis k = b.2 := by
    rw [← Equiv.eq_symm_apply]
    simp [axis]
  simp [crossing,exchange,target,Pi.single_apply,he]

/-- Wall orientation of an original configuration. -/
def oriented (σ : SpinConfiguration 2) : SpinConfiguration 2 := σ ∘ exchange

theorem oriented_continuous : Continuous oriented := continuous_pi fun _ => continuous_apply _

private theorem mirror_zero (k : Fin 3) (v : Site) : mirror k 0 v = Function.update v k (2*0 - v k) := rfl

theorem oriented_mirror (σ : SpinConfiguration 2) :
    oriented (reindex (mirror 0 0) σ) = Positive.Opposite.turn (oriented σ) := by
  funext v
  change σ (mirror 0 0 (exchange v)) = σ (exchange (mirror 2 0 v))
  apply congrArg σ
  funext k
  fin_cases k <;> simp [exchange,axis,Equiv.swap_apply_def,mirror_zero]

theorem oriented_lower (σ : SpinConfiguration 2) :
    oriented σ = Positive.Opposite.turn (reindex
      (Selection.Network.Eliminate.Origin.Outside.turn 0) σ) := by
  funext v
  change σ (exchange v) = σ (Selection.Network.Eliminate.Origin.Outside.turn 0 (mirror 2 0 v))
  apply congrArg σ
  funext k
  fin_cases k <;> simp [exchange,axis,Equiv.swap_apply_def,mirror_zero,
    Selection.Network.Eliminate.Origin.Outside.turn_apply]

def Within (h : ℕ) (s : Finset Bit) : Prop :=
  ∀ i ∈ area s, exchange i ∈ square h

theorem Within.unchanged (hs : Within h s) (B : Gate x y) (σ : SpinConfiguration 2)
    {v : Site} (hv : v ∉ square h) : oriented (B.change σ) v = oriented σ v := by
  have h₁ : exchange v ∉ area s := fun he => hv (by simpa only [twice] using hs _ he)
  change B.change σ (exchange v) = σ (exchange v)
  rw [Gate.change,CenterPlane.turn,ite_eq_right h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
