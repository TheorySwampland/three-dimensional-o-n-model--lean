module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Aligned

/-! Apply the fixed-support estimate to the station that produces the actual omitted integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Selection.Letter.Period
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Insertion
open Selection.Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
open Short.Free (Fields)
open Selection.Return.Local (Projection)
open Selection.Return.Local.Response (Moves lower)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open QFTInfra.Foundation (Point)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer (amount)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Selection.Return.Local.Level s he 3} {p : Projection z} {w : Neutral s}
    {α : ℝ} {U : Fields a α} {n M : ℕ} {hn : n ≤ M}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} {h : Slot.Room F (1/3) η (F.ratio.val^3)}
    {S : F.Solvable τ N r o V} {ξ : (Fin r → ℝ) → Table.Map F.Tone}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (t : Grade.Gain F o)
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (b : Station p w U hn φ ψ h S (t.down ∘ x) W)
    {J : Type} (γ v₀ : J → ℝ → Fin r → ℝ) (i : J)
    (hγ : AnalyticAt ℝ (γ i) 0) (h₀ : γ i 0 = 0)
    (hψ : Probe.Sampled (γ i) ψ)

open MeasureTheory
open NonGaussian (betaChi)
open Shield.Frontier.Letter.Activation.Record.Exterior.Response (Majorant omitted)
open Joining.Translation.Interior.Exterior (ratios margin)
variable {ν : Collision.State} {S₀ : LatticeFamily} {f₀ : RealTest}
    {G : Network.Flow.Frame κ} {g : G.Tables} {c : ℝ} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g ((t.down ∘ x) ∘ γ i) y)
    (hp : G.protect = F.protect) (hv : AnalyticAt ℝ (v₀ i) 0)
    (hz : ∀ l, Probe.jet n (fun t => v₀ i t l) =
      ((Separated.along hn φ).mapMatrix W *ᵥ velocity a ψ) l)
    {K u r₀ b₁ : ℝ} {X₁ : Finset Site}
    (ha : Flow.Room.Ample G N K) (hs : Start.Contact.Setup G N u)
    (hb : Start.Transfer.Bulk.Size G u r₀ b₁) [Nonempty κ]
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (ht : b.Printed D X)
    (hx : ∀ j, Precision.Seed.Bare.Rooted.ChartPrint t a.drift X j η x)
    (hcub : U.seed.Cubic)
    (hL : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a (M+1) ψ))
    (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hg : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f₀)
    (Y : Uniform t η x S γ v₀ G h.fit)
    {u₁ L₀ C₀ : ℝ} {a₁ : Wide}

include hγ h₀ hψ hp hv hz ha hs hb ht hx hcub hL hd hν hS hg hQ in
set_option maxHeartbeats 2500000 in
theorem selected (hbound : ∀ I : Flow.Family → Point 2 → ℝ,
    ExteriorBound F G η t.a (margin F N Y.R)
      (growth Y.K Y.C Y.H ^ n * coefficientCost F G N η Y.R Y.B Y.C Y.A) I →
      Majorant G u₁ r₀ X₁ a₁ t.a L₀ C₀ (fun w => Response.masked G N w (I w))) :
    ∃ f : Flow.Family → Network.Volume.Space → ℝ, Majorant G u₁ r₀ X₁ a₁ t.a L₀ C₀ f ∧
      omitted (e := e) (S := S) (v := v₀ i) (u := u) (r := r₀) (b := b₁) (a := a₁) n f := by
  exact ⟨_,hbound _ (station_bound (γ := γ) (v₀ := v₀) (hx 0).analytic (hx 0).base b i hγ h₀ hv hψ
    hL hcub (ratios e.period e.long) Y hz),
    Response.omitted_of_station (l := t) b hγ h₀ hψ e hp hv hz ha hs hb ht
    hx hd hν hS hg hQ a₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
