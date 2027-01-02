module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Mesh
import Mathlib.Tactic.Ring

/-! The two sensor calibrations share the exact fine axial distance and a common update radius in physical lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Equator.Rigid (axialUnit)
open Equator.Window.Ramp.Budget.Trial.Relay (FirstRate)

variable {A : Type} [Fintype A] {ψ : RealTest} {e : Tag.Gain} {ξ κ W H : ℝ}
    {P : Sensor (A × Tag.Bits) 0 l} {i : Fin 2}

open Recovery.Layer.Band.Tree (combine width_combine one)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Model Measured)
open Survey (axis)

theorem pair_range {E : ℕ} (hD : 409600 ≤ D) (hr : r.val = D)
    (hl : width m*D ≤ E) (hu : E < width m*(D+1)) (L : ℕ) :
    ∃ q : Spacing, meshRadius q = E*width L ∧
      Ranges r q L (axisRadius D (width (combine m L))) E 65 ∧
      Ranges r q (combine m L) (axisRadius D (width (combine m L))) D 65 := by
  have hE := (Nat.le_mul_of_pos_left D (width_pos m)).trans hl
  obtain ⟨q,he,h₁,h₂⟩ := Exchange.Axis.mesh (by omega : 0 < E) hl hu L
  have hw : width L ≤ width (combine m L) := by
    rw [width_combine]
    exact Nat.le_mul_of_pos_right _ (width_pos _)
  have ha : D*width (combine m L) ≤ E*width L := by
    rw [width_combine]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hl)
  have hb : E*width L ≤ (D+1)*width (combine m L) := by
    rw [width_combine]
    exact (Nat.mul_le_mul_right _ hu.le).trans_eq (by ring)
  exact ⟨q,he,axial_range hD hr hw ha (ha.trans_eq he.symm) (he.le.trans hb) h₁,
    axial_range hD hr le_rfl le_rfl (ha.trans_eq he.symm) (he.le.trans hb) h₂⟩

theorem broad (hD : 409600 ≤ D) (m L : ℕ) :
    10*width L ≤ axisRadius D (width (combine m L)) ∧
    10*width (combine m L) ≤ axisRadius D (width (combine m L)) := by
  have hw : width L ≤ width (combine m L) := by
    rw [width_combine]
    exact Nat.le_mul_of_pos_right _ (width_pos _)
  have hc : 10*width (combine m L) ≤ axisRadius D (width (combine m L)) :=
    Nat.mul_le_mul_right _ (by omega : 10 ≤ D/32)
  exact ⟨(Nat.mul_le_mul_left _ hw).trans hc,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
