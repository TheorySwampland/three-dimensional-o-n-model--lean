module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Bulk

/-! At order zero the uncovered integral is precisely the unscaled physical bulk display. This includes every finite support and the empty word. -/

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
    {α : ℝ} (U : Fields a α) {M : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 0)
    (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet 1)
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ 0
local notation "ξ₁" => velocity a ψ


set_option maxHeartbeats 2600000

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

variable {p w U φ ψ h G x W}
    (b : Station p w U (Nat.zero_le M) φ ψ h G x W)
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
    (e : Start.Local.Repricing F H c η o g (x ∘ γ) y)
    (hp : H.protect = F.protect)
    {v₀ : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v₀ 0)
    (hz : ∀ i, Probe.jet 0 (fun t => v₀ t i) =
      ((Separated.along (Nat.zero_le M) φ).mapMatrix W *ᵥ velocity a ψ) i)
    {K u r₀ b₁ : ℝ} {X₁ : Finset Site}
    (ha : Flow.Room.Ample H N K) (hs : Start.Contact.Setup H N u)
    (hb : Transfer.Bulk.Size H u r₀ b₁)
    [Nonempty κ]
    (ht : b.Printed D X)
    (hx : ∀ v : Flow.Family, Proper F v → Flow.Grade.Realizes a.drift (X v) (Flow.Mark.datum o η x v))
    (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hg : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f₀)

local notation "I₁" => Chain.field b.sheet.book (F₁) b.sheet.dual 0 (Chain.pulse K₁) F
local notation "R₀" => Start.Contact.raw F o η (x ∘ γ)
local notation "T₁" => RingHom.mapMatrix (Separated.along (Nat.zero_le M) φ) W *ᵥ ξ₁
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete

open Transfer.RealArc (column matrix sampled shrink)
open Shield.Frontier.Letter.Activation.Record.Arc (expands)
local notation "J₀" => Transfer.Bulk.display H N b₁ r₀ Set.univ (R₀ 0) (fun _ => R₀ 0)
  (column e G v₀ 0) (matrix e G 0) (sampled (shrink G) η (x ∘ γ) 0)

include hv hz in
theorem based (i : Fin r) : top 0 (T₁ i) = v₀ 0 i := by
  rw [← hz i,Probe.jet_top,Shield.Frontier.Letter.Activation.Record.Arc.zero]
  exact ((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).analyticAt _).comp hv

include hγ h₀ hψ e hp hv hz ha hs hb ht hx hd hν hS hg hQ

theorem zero (a₁ : Wide) (w₁ : Fiber H u r₀ X₁) :
    Seam.Full.response e G v₀ b₁ Set.univ 0 a₁ w₁ (fun _ => R₀ 0) -
        deriv (fun τ => R₀ τ w₁.val) 0 =
      -(∫ z in (Start.Local.region r₀ X₁)ᶜ, J₀ w₁.val z) := by
  have hL := Letter.Period.Magnetic.Axis.Mixed.arc_laws U.prepared p w U.positive.le hd hν hS
    hg hQ 0 (by omega) (Selection.Return.Local.Response.lower a (M+1) ψ)
  have ht' := b.actual 0 hL
  have ha' := analytic (Nat.zero_le M) hγ h₀ (lowered b hψ) hv hz e hp ht' ha hs w₁ a₁ hb
  have hw := proper e hp w₁.property
  have h₁ := actual b hγ h₀ hψ e hp hv hz ha hs hb ht hx hd hν hS hg hQ a₁ w₁
  have h₂ : ((0+1:ℕ):ℝ) * coeff 0 (fun τ => R₀ τ w₁.val) (0+1) =
      deriv (fun τ => R₀ τ w₁.val) 0 := by
    have hf := hx w₁.val hw
    have h₃ := hf.1.comp_of_eq hγ h₀
    refine (hψ.top_dot hf).symm.trans ?_
    rw [hψ hf,Probe.jet_deriv h₃,Probe.jet_top,Shield.Frontier.Letter.Activation.Record.Arc.zero h₃.deriv]
    rfl
  rw [Shield.Frontier.Letter.Activation.Record.Arc.zero ha',h₂] at h₁
  refine h₁.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun t => ?_)))
  have hu := Origin.display a.experiment.zero φ e ht' v₀ (based hv hz) hp ha hs hb w₁.property t
  rw [hu,masked]
  by_cases hy : (w₁.val,t) ∈ Transfer.Bulk.domain H N
  · rw [ite_eq_left hy,Set.indicator_of_mem (Set.mem_preimage.mpr hy)]
  rw [ite_eq_right hy,Set.indicator_of_notMem (fun h => hy (Set.mem_preimage.mp h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
