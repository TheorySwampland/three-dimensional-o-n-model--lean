module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Moved

/-! The sampled inverse used by the motor agrees entrywise with
the dual on the realized physical sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Magnetic.Recovery (Values pair exteriorRead)
open Flow.Mark (Book)
open Flow.Joint.Density (row localRead Gauged read Moved)
open Flow.Joint.Change (power array)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Neutral s)
    {α : ℝ} (U : Fields a α) {n M : ℕ} (hn : n ≤ M)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ n
local notation "ξ₁" => velocity a ψ
local notation "P₁" => exteriorRead hn φ h.fit.one h.upper η o x

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024


open Flow.Joint.Density (matrixRead)
open Flow.Mark (gram Trace)
open MvPowerSeries

variable {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {b : Book κ} {x}
    (heq : F.ends = b.ends) (hd : ∀ y, gram F U.form (D y) = y)
    (hp : F.Paid N F.bound) (c : Slot.Placement F (1/3))
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hr : b.Printed (U.jet M) (Fields.dual a M D) F ((Trace.jet a.drift M).diagram o η x))

local notation "Q₀" => Separated.Quotient a.drift M
local notation "π₀" => Separated.project a.drift M

include h heq hd hp c hx hx₀ hr in
theorem realized_dual :
    matrixRead a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) η x G.twin =
      Matrix.of (Book.entry (Print.change (Germ.specialize φ).toRingHom D)) := by
  have hi := Fields.inverse_jet (F := F) (D := D) M U hd
  have hs := Fields.dilation («J» := Q₀) (M := M) (φ := Separated.project a.drift M)
    U (U.projected M) F.ratio
  have hb₀ := Book.bridge (u := 1/3) (η := η) (γ := F.ratio.val^3) («J» := Q₀) (F := F) (L := U.jet M) (D := Fields.dual a M D)
    (b := b) (R := (Trace.jet a.drift M).diagram o η x)
    (r := π₀ (U.charge M F.ratio.val⁻¹))
  have hb₁ := hb₀ heq hi
  have hb := hb₁ hs h c hr
  have ht := Flow.Joint.Change.dual_read (D := Fields.dual a M D) (L := U.jet M)
    (hd := hi) a.drift M G hp hx hx₀ hb
  ext i j
  rw [matrixRead,Matrix.of_apply,Matrix.of_apply,twin_read G a.drift M hx hx₀ ht,
    Fields.dual,Print.change_entry,Print.change_entry]
  rfl

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Boundary.invariant (d : Boundary Q Δ F N V b) (K : Type) [CommRing K] [Algebra ℝ K] :
    Flow.Mark.Orbit.Invariant b K := by
  obtain ⟨c,hc⟩ := d.left
  obtain ⟨e,he⟩ := d.right
  exact Flow.Mark.Orbit.invariant d.spectrum.system d.spectrum.orthogonal d.basis K e c hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
