module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference

/-! The printed reference and the formal marked moments have identical constant coefficients in the full weighted table. -/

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


open Network.Flow (Realization Tuning Wide Steady)
open Network.Flow.Mark (Book)
open Network.Mobius.Table (Kit)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Print (change)

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {E : (κ → ℝ) →L[ℝ] κ → ℝ} {c : Book κ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}

local notation "ρ" => UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift M a.experiment.zero
local notation "V₀" => Network.Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val

theorem reference_printed (hr : Realization F N (normalizedKernel Q) Δ k f g E)
    (he : F.ends = c.ends) : c.Printed (u.read M ρ) E.toLinearMap F V₀ :=
  Book.printed_reference hr.fit he hr.prints hr.linear.dual (u.physical M)
    (u.similarity M ρ (u.ordinary M))

theorem slice {o : F.Tables} (hr : Realization F N (normalizedKernel Q) Δ k f g E)
    (he : F.ends = c.ends) (hd : change constantCoeff D = E.toLinearMap)
    (hv : Steady F.cost F.period_pos o V₀)
    {Y : Family → R} (hp : c.Printed u.form D F Y) (η : Wide) (i : F.Tone) :
    constantCoeff (Print.scaled F Y η.val i) = F.slice o η.width i := by
  refine Print.original (u.base 0) hp ?_ hv η i
  rw [hd]
  exact u.reference_printed 0 hr he

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
