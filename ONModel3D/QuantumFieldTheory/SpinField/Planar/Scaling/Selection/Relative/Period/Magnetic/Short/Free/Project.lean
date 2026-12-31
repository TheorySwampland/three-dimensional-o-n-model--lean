module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual

/-! Every magnetic moment, wall and inverse has a common formal representative over the stationary coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Separated (project)
open Profile (reduce)
open Print (Aligned change)
open Network.Flow (Tuning Realization)
open Network.Flow.Mark (gram Book)
open Network.Mobius.Table (Kit)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "π₀" => Letter.Period.Separated.project a.drift M

theorem aligned :
    Aligned (φ.comp (UniqueCFT.Rigidity.Arc.QuotientRing.read a.drift M)).toRingHom u.form H := by
  refine ⟨fun x => AlgHom.commutes _ _,fun w => ?_⟩
  rw [read,functional_word]
  exact u.lift.project M φ w

theorem base : Aligned constantCoeff u.form (u.read M ρ) := by
  refine ⟨fun x => ?_,fun w => ?_⟩
  · rw [← c_eq_algebraMap,constantCoeff_C]
    rfl
  rw [read,functional_word]
  exact u.lift.constant M w

set_option maxHeartbeats 1400000 in
theorem reduced : Aligned (Profile.reduce a.drift M).toRingHom u.form (u.read (J := Letter.Period.Separated.Quotient a.drift M) M π₀) :=
  by
    have h := u.aligned (J := Letter.Period.Separated.Quotient a.drift M) M π₀
    exact h

set_option maxHeartbeats 1400000 in
theorem projects : Speed.Depth.Radial.Magnetic.Word.Seed.Projects a M u.spectrum u.seed u.ratio u.pair u.form :=
  by
    intro w
    have h := (u.reduced M).moment w
    rw [read,functional_word] at h
    exact h

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {E : (κ → ℝ) →L[ℝ] κ → ℝ}

theorem formal_inverse (hr : Realization F N (normalizedKernel Q) Δ k f g E)
    (he : (g.comp f).comp E = 1) :
    ∃ D : Module.End R (κ → R), (∀ y, gram F u.form (D y) = y) ∧
      change constantCoeff D = E.toLinearMap :=
  (u.base 0).inverse ((u.physical 0).real_dual hr he)

set_option maxHeartbeats 1400000 in
theorem wall [DecidableEq κ] {c : Book κ} (he : F.ends = c.ends)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    (hd : ∀ y, gram F u.form (D y) = y) {s₀ : Network.Diagram.Shape}
    (x : Network.Diagram.Data s₀) (i : Network.Diagram.Chain s₀) (n : ℕ) :
    (c.matrixAt u.form F x i n).map (Profile.reduce a.drift M) *
      (Matrix.of (Book.entry D)).map (Profile.reduce a.drift M) = 1 :=
  by
    have hs := u.similarity (J := Letter.Period.Separated.Quotient a.drift M) M π₀ (u.projected M)
    have h := (u.reduced M).matrix he hd hs x i n
    exact h

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
