module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Diagram

/-! Whenever a table has the prescribed finite jet on its bounded coordinates, the same printed formula holds on all legal tuned families. -/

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


open Network.Flow (Fit Wide)
open Network.Flow.Mark (Book Trace gram)
open Profile (reduce)

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {η : Wide} {o : F.Tables}
    {x : (Fin r → ℝ) → Network.Table.Map F.Tone}
    {c : Book κ} {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}

local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Trace.jet a.drift M

def jet : Space Q₀ →ₗ[Q₀] Q₀ :=
  u.read (J := Q₀) M π₀

def dual (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (D : Module.End R (κ → R)) : Module.End (Letter.Period.Separated.Quotient a.drift M)
      (κ → Letter.Period.Separated.Quotient a.drift M) :=
  Print.change (J := Letter.Period.Separated.Quotient a.drift M) (Profile.reduce a.drift M).toRingHom D

theorem inverse_jet (h : ∀ y, gram F u.form (D y) = y) (y : κ → Q₀) :
    gram F (u.jet M) (dual a M D y) = y :=
  (u.reduced M).dual h y

set_option maxHeartbeats 1600000 in
theorem printed (h : Fit F) {Y : Family → R} (hp : c.Printed u.form D F Y)
    (hx : AnalyticAt ℝ x 0)
    (hr : ∀ i, Germ.sample a.drift M (fun z => x z i) =
      Profile.reduce a.drift M (Print.scaled F Y η.val i)) :
    c.Printed (u.jet M) (dual a M D) F ((τ).diagram o η x) := by
  have hu := u.reduced M
  have hs := u.similarity (J := Q₀) M π₀ (u.projected M)
  have hv := hu.printed hp
  have he := u.empty_word (J := Q₀) M π₀
  refine Print.from_trace (J := Q₀) (t := τ) (o := o) (η := η) h hs hv he hx ?_
  intro i
  exact (hr i).trans (Print.weight (F := F) (J := Q₀) (φ := (Profile.reduce a.drift M).toRingHom)
    (X := Y) (Y := Profile.reduce a.drift M ∘ Y) hu.scalar (fun _ _ _ => rfl) η.val i)

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
