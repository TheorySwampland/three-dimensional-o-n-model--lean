module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Calibration

/-! The sphere cutoff and the subtraction cap can shrink together. A positive schedule for the cap is arbitrary and independent of the chosen calibration. -/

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

variable {c s₀} (hcal : Calibrated b c) (hz : ‖s₀‖ = 1)
    (hE : MeasurableSet E) (hp : 0 < area.real E)
    (u : ℕ → ℝ) (hu : ∀ j, 0 < u j)

include ht hd hν hS hg hQ hcal hz hE hp hu in
theorem mobile (g : Graph) :
    Approach Set.univ (fun j => reading b D c E g s₀ (u j) j)
      (Jet.dot n (specialize ψ (g.value s₀ b.sheet.book U.form D F))) := by
  let d := Print.change (specialize ψ).toRingHom D
  have hD : Letter.Period.Magnetic.Insertion.Tree.Route.Dual d b.sheet.dual (D₁) := by
    constructor
    · intro i j
      rw [ht.dual,Print.change_entry]
      unfold d
      rw [Print.change_entry]
      exact b.agrees _
    intro i j
    unfold d
    rw [Print.change_entry]
    rfl
  have hv : specialize ψ (g.value s₀ b.sheet.book U.form D F) =
      g.value s₀ b.sheet.book (U.read (M+1) Ψ) d F :=
    Stitch.graph_aligned b.sheet.book s₀ (U.aligned (M+1) Ψ) F g D
  have ha := b.adjacent
  rw [b.lower_form] at ha
  rw [hv]
  refine Stitch.graph_limit b.sheet.book s₀ F g ha hD ?_
    (K := fun j => test (F₁) (I₁) (u j) (Clip.width F N j) (c j) s₀)
    (T := fun _ => dual (D₁) E s₀)
    (fun _ _ => Approach.fixed (distribute hz hE hp _))
  intro t
  refine varying hz (δ := 1) one_pos u hu (F₁) (I₁) c (Clip.width F N) ?_
  obtain ⟨θ,d',hθ,hA,he⟩ := hcal
  have hL := Letter.Period.Magnetic.Axis.Mixed.arc_laws U.prepared p w U.positive.le hd hν hS hg hQ n
    (by omega) (Selection.Return.Local.Response.lower a (M+1) ψ)
  rw [funext he]
  have hh := (compare p w U b.moves hθ hL F N hz (δ := 1) one_pos
    (fun j => j • Network.Flow.Joint.Density.Annulus.total (band 0 F.ratio.val⁻¹ 1) θ + d' + Z₀) t).add
    (b.test_limit 0 hL hθ hA hd hν hS hg hQ t)
  simpa only [test,zero_add,sub_add_cancel] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
