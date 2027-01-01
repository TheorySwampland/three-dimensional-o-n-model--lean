module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Attached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Coeff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Constant chart matrices act as the scalar extensions of the real fold and spread. Their retraction is unchanged on the measured quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Fit Family Wide Tuning)
open Network.Flow.Mark (Space Exterior panel gram Chain Trace Book Linked observe)
open Network.Flow.Slot (Room Placement Local)
open Network.Flow.Joint.Change (array realArray power solution kernelMatrix weightedPanel localColumn)
open Network.Flow.Mark.Group (coeff coeff_fixed action)
open Letter.Period (Neutral)
open Letter.Period.Magnetic.Germ (sample)
open Recovery.Letter.Restart.Symmetry (Group3)
open Free (Fields)
open scoped Matrix

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype τ]

def ColumnFix {J : Type} [CommRing J] [Algebra ℝ J]
    (C : Chain κ J (Space J)) (S₀ : (τ → ℝ) →L[ℝ] κ → ℝ) : Prop :=
  ∀ (y : τ → J) (g : Group3), action J g (C.F (coeff J S₀ *ᵥ y)) = C.F (coeff J S₀ *ᵥ y)

theorem real_coeff (Z : ι → MvPowerSeries ι ℝ) (M : ℕ) (L : (κ → ℝ) →L[ℝ] τ → ℝ) :
    realArray Z M L = coeff (Letter.Period.Separated.Quotient Z M) L := by
  ext i j
  rw [Network.Flow.Joint.Change.realArray_entry,Trace.scalar_one («R» := Letter.Period.Separated.Quotient Z M)]
  rfl

theorem real_retract (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {P : (κ → ℝ) →L[ℝ] τ → ℝ} {S₀ : (τ → ℝ) →L[ℝ] κ → ℝ} (hs : ∀ y, P (S₀ y) = y)
    (v : τ → Letter.Period.Separated.Quotient Z M) :
    realArray Z M P *ᵥ realArray Z M S₀ *ᵥ v = v := by
  rw [real_coeff,real_coeff]
  have h := coeff_fixed (J := Letter.Period.Separated.Quotient Z M) S₀ P v (fun _ => hs _)
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
