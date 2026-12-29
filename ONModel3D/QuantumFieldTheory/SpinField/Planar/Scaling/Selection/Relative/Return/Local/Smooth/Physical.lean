module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Physical

/-! One visit threshold suffices for all stationary algebras,
all label multiplicities and all requested bands. The frequency
of the underlying letter channel is fixed before the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Product (joint defect)
open Filter
open scoped Topology

variable {q : ℕ}

open Equator.Law (dimension)
open Meet.Restart NonGaussian
open Digit.Hole (ShiftedTail)

def Available (s : Setup v r) : Prop :=
  ShiftedTail v ∧ ∀ T ≥ (3:ℝ), Nonempty (Spectrum s T)

theorem Available.estimates (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B) :
    Grid.Estimates (width m) (separated q) (gridRead a M L P) :=
  Smooth.estimates a M P L h.1 h.2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem physical (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {Q : FieldLaw 2} {m r : ℕ} {v : Model Q (dimension p Q) m A}
      (s : Setup v r), Q ∈ clusterLaws ν S p → Tagged.Visits ν δ v.interior v.q →
      Low.Inner v → Available s := by
  obtain ⟨δ,hδ,ht⟩ := Digit.Hole.shifted_tail hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ Q m r v s hQ hv hi
  refine ⟨ht v hv,?_⟩
  intro T hT
  obtain ⟨hin,hout⟩ := Band.physical hν hS hp hw hQ hi hT
  exact Band.spectrum s hT hout hin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
