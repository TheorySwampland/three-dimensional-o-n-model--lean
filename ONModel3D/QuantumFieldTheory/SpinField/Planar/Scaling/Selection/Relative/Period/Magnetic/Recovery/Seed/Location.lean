module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Spot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All

/-! Transport the ordinary cubic reading to a prescribed sphere. Only the vacuum case uses the zero degree response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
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

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Short.Free (Fields)
open Magnetic.Germ (sample specialize)
open Network.Flow (Family Wide)
open Network.Flow.Mark.Book (Remote)
open Network.Flow.Slot (Mass Room)
open scoped Matrix

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u : Fin r → Jet ℂ n) {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {q : ℝ}
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w


open Network.Flow (Sphere Fit)
open Network.Flow.Mark (undo)
open QFTInfra.Foundation (radius Point)
open Placement (Layout)
open Insertion (density)
open Short.Free (placed)
open Network.Flow.Slot (point)

variable {p w U u} {P Q' : Probes n F q} {R₀ : Family → Jet ℂ n}
    {V : Values n (Mass F q)} (hV : Recognizes p w U u ψ P V)
    (hp : Full.Chart η P R₀) (hr : Initial.Place.Invariant F R₀)
    (hf : Fit F) (hq : q < 1/2)
    (hu : Response.Moves a (M+1) w ψ u)
    (hl : Axis.Mixed.Laws p w U.spectrum U.seed U.ratio (Response.lower a (M+1) ψ))
    (L : Layout F q q 1) {O : Family}

include hV hp hr hu hl in
theorem location (hg : radius (L.center 0) + (L.scale 0).val ≤ 1)
    (ho : Network.Flow.Mark.Exterior O) (hO : Remote F O) :
    pair (P O) (fun i => L.product η hf.one hq (fun _ => V i)) =
      (L.scale 0).val^3 • density p w U ψ u O (L.center 0) := by
  have hc : Remote F (recenter L O) :=
    back_remote (g := frameAt L 0) hO hg (L.period 0)
  have he : Network.Flow.Mark.Exterior (recenter L O) :=
    back_exterior (g := frameAt L 0) hf.one hO ho hg (L.period 0)
  rw [recenter_jet L hp hp hr hf hq (fun w => ⟨hO.join hf hq (L.valid (fun _ => w)),
    Network.Flow.Slot.tuned_join F hO.tuned (L.valid (fun _ => w)).2.1⟩) hc,hV _ he hc]
  by_cases hn : O.1 = 0
  · rw [Insertion.empty_density p w U hu (show (recenter L O).1 = 0 from hn),Insertion.empty_density p w U hu hn,smul_zero]
  have ht := Insertion.source_placed p w U hu hl (frameAt L 0) he
    (Nat.pos_of_ne_zero hn)
  rw [recenter,back_again ho.1] at ht
  exact ht.symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
