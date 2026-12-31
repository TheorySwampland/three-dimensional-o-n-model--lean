module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Calibration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Centered neutral insertions embed into the cubic output and intertwine its exact transfer. -/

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

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Letter.Period (Neutral)
open scoped RealInnerProductSpace
variable (w : Neutral s)

def embedding : Matrix I₃ (Fin r) J :=
  Matrix.of fun i k => φ (u.spectrum.entry a M i (w.centered k))

def motion : Matrix (Fin r) (Fin r) J :=
  1 + (w.increment.map (a.eval M)).map φ

theorem motion_law : transfer M u φ * embedding M u φ w =
    embedding M u φ w * motion M φ w := by
  let V := u.spectrum
  let p₀ := Smooth.toLowRows (V.outside.low le_rfl) V 3
  have h := p₀.match_block a M w (V.inside.low le_rfl)
  have hm := congrArg (Matrix.map · φ) h
  rw [Matrix.map_mul,Matrix.map_mul] at hm
  have ht : transfer M u φ =
      1 + (((a.eval M).toRingHom.mapMatrix (V.layer 3).increment).map φ) := by
    change φ.toRingHom.mapMatrix (step a M V 3) = _
    rw [step,map_add,map_one]
    rfl
  rw [ht,motion,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  exact congrArg (embedding M u φ w + ·) hm.symm

theorem multiple_law (k : ℕ) (x : Fin r → J) :
    transfer M u φ ^ k *ᵥ embedding M u φ w *ᵥ x =
      embedding M u φ w *ᵥ motion M φ w ^ k *ᵥ x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_mulVec,motion_law,
      ← Matrix.mulVec_mulVec,pow_succ',← Matrix.mulVec_mulVec]

variable (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = residue a.drift M a.experiment.zero y)

include hσ

theorem embedding_base (i : I₃) (j : Fin r) :
    σ (embedding M u φ w i j) = ⟪s.vector j,modeVector v i.val⟫ := by
  let V := u.spectrum
  rw [embedding,Matrix.of_apply,hσ,Band.Spectrum.entry,Pair.residue_eval]
  exact Projection.centered_base (Smooth.toLowRows (V.outside.low le_rfl) V 3) w i j

theorem gram_base : (embedding M u φ w).transpose.map σ * (embedding M u φ w).map σ = 1 := by
  let V := u.spectrum
  let p₀ := Smooth.toLowRows (V.outside.low le_rfl) V 3
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Matrix.one_apply,
    embedding,Matrix.of_apply,hσ,Band.Spectrum.entry,Pair.residue_eval]
  exact Projection.centered_gram p₀ w i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
