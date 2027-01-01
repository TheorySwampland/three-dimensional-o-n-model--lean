module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Twin

/-! Build the local physical station from a single analytic representative
and the two readings of its cubic chart. -/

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

open MvPowerSeries
open Flow.Mark (gram Trace)
open Flow.Joint.Change (localColumn)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (specialize sample)

variable {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {b : Book κ} {X : Family → MvPowerSeries (Fin r) ℝ}
    (c : Slot.Placement F (1/3)) (d : G.PeriodData)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) (hs : G.spread = Network.Flow.Frame.array S)
    (boundary : Boundary Q Δ F N V b)
    (heq : F.ends = b.ends) (hd : ∀ y, gram F U.form (D y) = y)
    (hp : b.Printed U.form D F X)
    (ha : Flow.Room.Spacious F N F.bound)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (ht : ∀ i, sample a.drift M (fun z => x z i) = reduce a.drift M (Print.scaled F X η.val i))
    (hr : Recorded w U h G x W c S)
    (hf : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (hu : Moves a (M+1) w ψ (velocity a ψ))

local notation "Q₀" => Separated.Quotient a.drift M
local notation "π₀" => Separated.project a.drift M

include d hs heq ha hx hx₀ ht hr hf hu boundary hd hp in
theorem construct : ∃ t : Station p w U hn φ ψ h G x W, t.sheet.book = b ∧
    t.sheet.dual = Print.change (Germ.specialize φ).toRingHom D := by
  have hpr := Fields.printed (F := F) (o := o) (D := D) (c := b)
    (Y := X) (η := η) (x := x) M U h.fit hp hx ht
  have hsi := U.similarity («J» := Q₀) M (π₀) (U.projected M)
  have hm₀ := Book.moved (F := F) (b := b) («J» := Q₀) (L := U.jet M) (D := Fields.dual a M D)
    (R := (Trace.jet a.drift M).diagram o η x) h.fit
  have hm := hm₀ hsi hpr
  have hρ := Fields.gauged (c := b) (D := Fields.dual a M D) (o := o) (η := η) (y := x) M U h.fit c.lattice hx hx₀ hpr G.steady ((realForm n).val.comp (Separated.evaluate hn φ))
  have hv := realized_dual U hn φ h G heq hd boundary.valid.paid c hx hx₀ hpr
  have hr₁ := Recovery.Seed.physical_column p w U hn hf (velocity a ψ) h o hx W d c S hx₀
    hr.exterior
  have hr₂ := column_pair hn φ ψ h G W c S d hx hx₀
  let L := Recovery.Local.Link.realize (o := o) U hn φ h c
    (boundary.invariant (Jet ℂ n)) heq hd hp hx ht
  let Y := Recovery.Seed.column hn φ W
    (fun j t => localColumn G h c S (x t) (Pi.single j 1)) (velocity a ψ)
  exact ⟨⟨L,boundary,rfl,rfl,hx₀,ha,boundary.valid.paid,hf,hu,d,S,hs,hm,
    hr.period,Y,hr₁,hr₂,hρ,hv⟩,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
