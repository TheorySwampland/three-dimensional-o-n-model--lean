module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Weighted
import Mathlib.Tactic.Linarith

/-! A common cutoff sequence remains valid when the spherical weights and
each local pole are chosen after the measured graph. -/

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


variable {c} (hcal : Calibrated b c) {m₀ : Model F} {ι : Type}
    {p₀ : ι → Atlas.Space} {S : Finset ι} {r₀ : ℝ}
    {I : Type} [Fintype I] {f : I → Atlas.Space}
    (hv : m₀.Valid p₀ r₀ S g) (hr : m₀.radius*r₀ ≤ 1)
local notation "P₀" => Graph.chosen (Spherical.Projection.Registration.Model.guard m₀) (R₀) g

include ht hc hd hν hS hg hQ hcal hv hr


theorem shared_schedule {a₀ : I → Atlas.Space → ℝ} (hw : Sharing a₀) (hz : ∀ i, ‖f i‖ = 1)
    (hf : ∀ i, g.Clearance (m₀.guard/2) F.ratio.val (f i))
    (hE : MeasurableSet E) (hp : 0 < area.real E)
    (u : ℕ → ℝ) (hu : ∀ j, 0 < u j) (L : Module.Dual ℝ J) :
    let R := fun z j => reading b D c E g z (u j) j
    (∀ᶠ j in atTop, ∀ i, Integrable (fun y => a₀ i (Atlas.chart (f i) y) * L (R (f i) j y))) ∧
    Tendsto (weighted a₀ f R L) atTop (𝓝 (L (Jet.dot n
      (specialize ψ (g.value (P₀) b.sheet.book U.form D F))))) := by
  have hn₀ := Graph.chosen_norm m₀.guard (R₀) g
  have hl₀ : 2 ≤ m₀.guard := by
    have hb := (Graph.span h.fit m₀.spacing).1
    linarith only [hb,h.fit.protect]
  have hc₀ := hv.2.1.chosen_clear hl₀ F.ratio_ge
    (fun i => (Mixed.Pocket.radius_bound hv i).trans hr)
  have hL := Letter.Period.Magnetic.Axis.Mixed.arc_laws U.prepared p w U.positive.le hd hν hS hg hQ n
    (by omega) (Selection.Return.Local.Response.lower a (M+1) ψ)
  refine weighted_limit (f := fun z j => reading b D c E g z (u j) j)
    (x := Jet.dot n (specialize ψ (g.value (P₀) b.sheet.book U.form D F)))
    hw hn₀ hz (mobile ht hd hν hS hg hQ hcal hn₀ hE hp u hu g) ?_ L
  intro i j y hy
  exact value_change b.sheet.book b.sheet.dual (D₁) E (u j) (Clip.width F N j)
    (c j) hn₀ (hz i) hy
    (Conformal.read_compatible p w U (Selection.Return.Local.Response.lower a (M+1) ψ)
      hc hL hn₀ (hz i))
    (Conformal.pulse_compatible p w U hn₀ (hz i) b.moves hc hL hy)
    h.fit hv.2.1 m₀.spacing hv.2.2.1 hc₀ (hf i)


theorem division_schedule {s₀ : I → Set Atlas.Space} (hw : Division s₀) (hz : ∀ i, ‖f i‖ = 1)
    (hf : ∀ i, g.Clearance (m₀.guard/2) F.ratio.val (f i))
    (hE : MeasurableSet E) (hp : 0 < area.real E)
    (u : ℕ → ℝ) (hu : ∀ j, 0 < u j) (L : Module.Dual ℝ J) :
    let R := fun z j => reading b D c E g z (u j) j
    Tendsto (divided s₀ f R L) atTop (𝓝 (L (Jet.dot n
      (specialize ψ (g.value (P₀) b.sheet.book U.form D F))))) := by
  have hh := (shared_schedule ht hc hd hν hS hg hQ hcal hv hr hw.sharing hz hf hE hp u hu L).2
  exact hh.congr' (.of_forall fun j => Finset.sum_congr rfl fun i _ => hw.integral i (f i) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
