module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Registered

/-! Retain the common principal part, finite calibration, and motor drift inside the proof of the intrinsic cutoff. These data are shared by all registrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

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
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Network.Flow.Family → ℝ}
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
    {X : Network.Flow.Family → MvPowerSeries (Fin r) ℝ}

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
local notation "Z₀" => Network.Flow.Joint.Density.row (π₁) (T₁) (Flow.Joint.Density.read o η x a.drift M G.motor.drift)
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

def Calibrated (b : Station p w U hn φ ψ h G x W) (c : ℕ → Jet ℂ n) : Prop :=
  ∃ (θ : Vector → J) (d : J),
    Principal (V := U.spectrum) (f := U.seed) p w ψ (velocity a ψ) θ ∧
    Flow.Joint.Density.Actual.Aligned F N (F₁)
      (Chain.field b.sheet.book (F₁) b.sheet.dual 0 (I₁) F)
      (e₀) (Network.Flow.Joint.Density.Annulus.total (band 0 F.ratio.val⁻¹ 1) θ) d ∧
    ∀ j, c j = j • Network.Flow.Joint.Density.Annulus.total (band 0 F.ratio.val⁻¹ 1) θ + d + Z₀

include hd hν hS hg hQ

theorem calibration (b : Station p w U hn φ ψ h G x W) : ∃ c, Calibrated b c := by
  have hL := Letter.Period.Magnetic.Axis.Mixed.arc_laws U.prepared p w U.positive.le hd hν hS hg hQ n
    (by omega) (Selection.Return.Local.Response.lower a (M+1) ψ)
  obtain ⟨θ,hθ⟩ := principal p w ψ ξ₁ U.prepared
  obtain ⟨d,ha⟩ := b.aligned 0 hL hθ
  exact ⟨fun j => j • Network.Flow.Joint.Density.Annulus.total (band 0 F.ratio.val⁻¹ 1) θ + d + Z₀,θ,d,hθ,ha,fun _ => rfl⟩

variable {c s₀} (hcal : Calibrated b c) (hz : ‖s₀‖ = 1)
    (hE : MeasurableSet E) (hp : 0 < area.real E) (hδ : 0 < δ)

include ht hcal hz hE hp hδ in
theorem whole (g : Graph) :
    Approach Set.univ (reading b D c E g s₀ δ)
      (Jet.dot n (specialize ψ (g.value s₀ b.sheet.book U.form D F))) := by
  obtain ⟨θ,d,hθ,ha,he⟩ := hcal
  have hL := Letter.Period.Magnetic.Axis.Mixed.arc_laws U.prepared p w U.positive.le hd hν hS hg hQ n
    (by omega) (Selection.Return.Local.Response.lower a (M+1) ψ)
  rw [funext he]
  refine reading_limit _ g ht hz hE hp fun t => ?_
  have hh := (compare p w U b.moves hθ hL F N hz hδ
    (fun j => j • Network.Flow.Joint.Density.Annulus.total (band 0 F.ratio.val⁻¹ 1) θ + d + Z₀) t).add
    (b.test_limit 0 hL hθ ha hd hν hS hg hQ t)
  simpa only [test,zero_add,sub_add_cancel] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
