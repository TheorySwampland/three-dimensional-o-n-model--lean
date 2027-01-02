module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Actual
import Mathlib.Tactic.Positivity

/-! Use the same station, inverse and physical arc both to identify the omitted response and to dominate it uniformly on the fixed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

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
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ n
local notation "ξ₁" => velocity a ψ


set_option maxHeartbeats 2600000

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

variable {p w U hn φ ψ h G x W}
    (t : Flow.Grade.Gain F o)
    (b : Station p w U hn φ ψ h G (t.down ∘ x) W)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}

local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1)
  (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "Ψ" => Selection.Return.Local.Pair.jetRead a (M+1) ψ
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)

open MeasureTheory Filter
open NonGaussian (betaChi)
open Flow.Room (Proper Enclosure)
open Network.Volume (Space)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
open scoped Topology
variable {ν : Collision.State} {S₀ : LatticeFamily} {f₀ : RealTest}
    {γ : ℝ → Fin r → ℝ}
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (hψ : Probe.Sampled γ ψ)
    {H : Network.Flow.Frame κ} {g : H.Tables} {c : ℝ} {y : ℝ → Table.Map H.Tone}
    (e : Start.Local.Repricing F H c η o g ((t.down ∘ x) ∘ γ) y)
    (hp : H.protect = F.protect)
    {v₀ : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v₀ 0)
    (hz : ∀ i, Probe.jet n (fun t => v₀ t i) =
      ((Separated.along hn φ).mapMatrix W *ᵥ velocity a ψ) i)
    {K u r₀ b₁ : ℝ} {X₁ : Finset Site}
    (ha : Flow.Room.Ample H N K) (hs : Start.Contact.Setup H N u)
    (hb : Transfer.Bulk.Size H u r₀ b₁)
    [Nonempty κ]
    (ht : b.Printed D X)
    (hx : ∀ j, Precision.Seed.Bare.Rooted.ChartPrint t a.drift X j η x)
    (hc₀ : c = t.a) (hcost : c * F.cost ≤ H.cost)
    (hη : η.val ≤ 1/2) (hcub : U.seed.Cubic)
    (hL : Letter.Period.Magnetic.Axis.Mixed.Laws p w U.spectrum U.seed U.ratio
      (Selection.Return.Local.Response.lower a (M+1) ψ))
    {u₁ : ℝ} (hu : u₁ ≤ 1)
    (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hg : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f₀)

local notation "I₁" => Chain.field b.sheet.book (F₁) b.sheet.dual 0 (Chain.pulse K₁) F
local notation "R₀" => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete

open Shield.Frontier.Letter.Activation.Record.Exterior.Response (Majorant omitted)
include hγ h₀ hψ e hp hv hz ha hs hb ht hx hd hν hS hg hQ hc₀ hcost hη hcub hL hu

theorem priced (X₁ : Finset Site) (a₁ : Wide) (hw : η.val ≤ a₁.val) :
    ∃ (f : Flow.Family → Space → ℝ) (L K' : ℝ), 0 ≤ K' ∧
      Majorant H u₁ r₀ X₁ a₁ c L K' f ∧
      omitted (e := e) (S := G) (v := v₀) (u := u) (r := r₀) (b := b₁) (a := a₁) n f := by
  have hc : t.a * F.cost ≤ H.cost := by rw [← hc₀]; exact hcost
  obtain ⟨L,K',_,hK',hbound⟩ :=
    Joining.Translation.Interior.Exterior.result t (hx 0).analytic (hx 0).base hc hη b 0 hcub hL
      e.period e.long hp hu hw r₀ X₁ (top n)
  refine ⟨fun v z => masked H N v (fun y => top n (I₁ v y)) z,L,K',hK',?_,?_⟩
  · intro v z hL
    simp only [hc₀,Response.masked,Set.indicator_apply]
    split
    · exact hbound v z hL
    rw [norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hK' (Slot.price_pos ..).le) (by positivity)
  exact omitted_of_station (l := t) b hγ h₀ hψ e hp hv hz ha hs hb ht hx hd hν hS hg hQ a₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
