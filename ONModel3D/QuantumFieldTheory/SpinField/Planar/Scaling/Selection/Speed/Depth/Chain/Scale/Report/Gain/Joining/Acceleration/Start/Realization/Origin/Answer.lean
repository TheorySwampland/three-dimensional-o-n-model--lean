module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Correction

/-! Certify the separated answer and all marked seams for every proper diagram without restricting its breadth or discarding the empty graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Letter.Period Letter.Period.Magnetic Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Insertion.Tree (Template)
open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Magnetic.Germ (specialize)
open Spherical.Mixed (Graph)
open UniqueCFT.Rigidity.Profile (Vector)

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


set_option maxHeartbeats 2600000

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

variable {p w U hn φ ψ h G x W}
    (b : Station p w U hn φ ψ h G x W)
    (D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ))
    {X : Family → MvPowerSeries (Fin r) ℝ}

local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1)
  (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "Ψ" => Selection.Return.Local.Pair.jetRead a (M+1) ψ
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => Matrix.of (fun i j => -Jet.dot n (specialize ψ (Book.entry D i j)))

open Spherical.Atlas (area change openDomain)
open MeasureTheory
open Network.Flow.Joint.Density.Annulus (Total total)
open NonGaussian (betaChi)
open Filter

variable {ν : Collision.State} {S₀ : LatticeFamily} {f₀ : RealTest}
    {δ : ℝ} (c : ℕ → Jet ℂ n) (E : Set Spherical.Atlas.Space) (g : Graph)
    (s₀ : Spherical.Atlas.Space)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁
local notation "Z₀" => row (π₁) (T₁) (Flow.Joint.Density.read o η x a.drift M G.motor.drift)
local notation "I₁" => Chain.pulse K₁

open Spherical
open Flow.Joint.Density.Actual (Aligned)
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
open scoped Topology
variable [Nonempty κ] {b D E g}
    (ht : b.Printed D X) (hc : U.seed.Cubic)
    (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hg : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f₀)
local notation "e₀" => (Φ) (U.charge (M+1) (Subtype.val (F.finer N.soft)))
local notation "R₀" => Subtype.val F.ratio

open Insertion.Tree
open Insertion.Tree.Route (hit)
open Flow.Room (Proper Housed Pane)
open Flow.Joint.Density (wing seamAt)
open Motor (capped)
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "U₁" => U.read (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)
local notation "q₀" => (fun v m => markSphere F.ratio v m)
local notation "u₀" => (fun v m k i => capped F k i (wing F v m k))

def Solved (_b : Station p w U hn φ ψ h G x W)
    (X : Family → MvPowerSeries (Fin r) ℝ) : Prop :=
  ∀ v : Family, Proper F v →
    Jet.dot n (specialize ψ (X v)) =
      A₀ G.motor.answer (v,Motor.shelter F N v) +
        ∑ m ∈ Flow.Room.markSet v, A₀ (seamAt G.motor m) v

variable {K : ℕ → Vector → Route.Test n} {C : ℕ → Vector → Matrix κ κ (Jet ℂ n)}
    {H : Route.Test n}

local notation "r₁" => (fun l y => Route.sample b.sheet.book b.sheet.form (K l y)
  b.sheet.dual (C l y) y F)
local notation "R₁" => (fun l y => Template.read b.sheet.form (K l y))

include ht

theorem answer
    (hK : ∀ z, Approach Set.univ (fun l y => K l y z) (H z))
    (hC : ∀ i j, Approach Set.univ (fun l y => C l y i j) (-Jet.dot n (specialize ψ (Book.entry D i j))))
    (ha : Route.Adjacent (U₁) b.sheet.form H)
    (hAnswer : ∀ v g, Housed F N v g →
      Approach Set.univ (fun l y => (R₁ l y).root (r₁ l y v)) (A₀ G.motor.answer (v,g)))
    (hs : ∀ v, Proper F v → ∀ m, IsMark v m → ∀ k i,
      Approach {y | hit y (q₀ v m) = !k}
        (fun l y => (R₁ l y).root (r₁ l y (u₀ v m k i)))
        (A₀ (G.motor.side k i) (wing F v m k))) : Solved b X := by
  have hl := ht.link_row (ht.facing_answer hK hC ha hAnswer)
  intro v hv
  exact ht.certify hK hC ha hv (hAnswer _ _ (b.ample.ample.margins.shelter h.fit hv))
    (b.correction hC hs hl _ hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
