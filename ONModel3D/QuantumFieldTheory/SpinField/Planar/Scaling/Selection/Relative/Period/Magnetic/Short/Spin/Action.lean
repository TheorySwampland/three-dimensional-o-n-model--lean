module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Turn

/-! Magnetic labels and rotation matrices in the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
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

variable {q : ℕ} {T : ℝ}

open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

def label (k : Fin 2) : Label s :=
  ⟨3,Δ,V.layer Δ,fun j => (V.dual Δ).row j (embed (p.test k))⟩

def vector (k : Fin 2) (i : D) : B := V.entry a M i (embed (p.test k))

def coord (e : ℝ) (x : Test) (i : EnergyIndex v 3 e) : B := V.entry a M i x

theorem column_label (k : Fin 2) :
    column a M V Δ (label V p k) = vector a M V p k := by
  funext i
  change a.eval M ((V.dual Δ).row i ((V.layer Δ).normalized 0
    (fun j => (V.dual Δ).row j (embed (p.test k))))) = _
  rw [Band.Frame.normalized_zero,Band.Frame.synth_apply,map_sum]
  simp only [map_smul,smul_eq_mul,(V.dual Δ).exact_column,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  rfl

theorem vector_origin (hf : Full K Δ) (k : Fin 2) (i : D) :
    ρ (vector a M V p k i) = pairing v k i.val := by
  rw [vector,Band.Spectrum.entry,Pair.residue_eval,(V.dual Δ).base,Series.initial,p.real hf]

def rotate (e : ℝ) (g : Group3) : Matrix (EnergyIndex v 3 e) (EnergyIndex v 3 e) B :=
  Matrix.of (turnMatrix a M g V e)

theorem rotate_coord (he : e ≤ 3) (g : Group3) (x : Test) :
    (rotate a M V e g).mulVec (coord a M V e x) = coord a M V e (turn v r g x) :=
  funext fun i => (turn_entry a M g V he i x).symm

theorem rotate_vector (hd : Δ ≤ 3) (g : Group3) (k : Fin 2) :
    (rotate a M V Δ g).mulVec (vector a M V p k) =
      coord a M V Δ (embed (v.U.onTest v.fixed g (p.test k))) := by
  change (rotate a M V Δ g).mulVec (coord a M V Δ (embed (p.test k))) = _
  rw [rotate_coord a M V hd,turn,linear_embed]

private theorem embed_neg (x : regular v.fixed) : embed (-x) = -(embed x : Test) := by
  apply Series.ext
  intro d
  rw [map_neg,term_embed,term_embed]
  split <;> simp

theorem rotate_negative (hd : Δ ≤ 3) :
    (rotate a M V Δ reflect).mulVec (vector a M V p 0) = -vector a M V p 0 := by
  rw [rotate_vector a M V p hd,p.negative]
  funext i
  simp only [coord,vector,Band.Spectrum.entry,embed_neg,map_neg,Pi.neg_apply]

theorem rotate_positive (hd : Δ ≤ 3) :
    (rotate a M V Δ reflect).mulVec (vector a M V p 1) = vector a M V p 1 := by
  rw [rotate_vector a M V p hd,p.positive]
  rfl

theorem rotate_exchange (hd : Δ ≤ 3) :
    (rotate a M V Δ exchange).mulVec (vector a M V p 0) = vector a M V p 1 := by
  rw [rotate_vector a M V p hd,p.second]
  rfl

theorem rotate_odd (hd : Δ ≤ 3) (k : Fin 2) :
    (rotate a M V Δ halfTurn).mulVec (vector a M V p k) = -vector a M V p k := by
  rw [rotate_vector a M V p hd,p.odd_test]
  funext i
  simp only [coord,vector,Band.Spectrum.entry,embed_neg,map_neg,Pi.neg_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
