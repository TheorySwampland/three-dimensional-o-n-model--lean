module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Uniform

/-! Select the estimates simultaneously on all input directions using any one stationary sample for the nonzero reference denominators. -/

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
    {t : Grade.Gain F o}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (b : Station p w U hn φ ψ h S (t.down ∘ x) W)
    {J : Type} {γ v₀ : J → ℝ → Fin r → ℝ}
    (i : J) (hγ : AnalyticAt ℝ (γ i) 0) (h₀ : γ i 0 = 0)
    (hv : AnalyticAt ℝ (v₀ i) 0)
    (hψ : Acceleration.Start.Realization.Probe.Sampled (γ i) ψ)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a (M+1) ψ))
    (hu : U.seed.Cubic)
    {G : Network.Flow.Frame κ}
    (hr : G.ratio.val = F.ratio.val)
    (hc : t.a * F.cost ≤ G.cost)
    (Y : Uniform t η x S γ v₀ G h.fit)

open Joining.Translation.Interior.Reflection (sampled_lower)

local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ velocity a ψ
local notation "P₁" => Flow.Joint.Density.atPlace η (t.down ∘ x) a.drift M (π₁) (T₁) S.density
local notation "I₁" => Chain.field b.sheet.book (F₁) b.sheet.dual 0 (Chain.pulse K₁) F
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

open Shield.Spectator.Family (Across)

include hx hb b hr hc in
theorem common {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : J → X} (hd : ∀ i, ‖δ i‖ ≤ 1)
    {Γ : X → Fin r → ℝ} (hΓ : AnalyticAt ℝ Γ 0) (hz : Γ 0 = 0)
    (hv : Across δ v₀) :
    Nonempty (Uniform t η x S (along Γ δ) v₀ G h.fit) := by
  refine uniform_of_catalog t η hx hb hr hc h.fit S hd hΓ hz hv ?_
  intro K B hK hB hP
  exact catalog_of_station b hd hΓ hz hK hB (one_pos.trans_le t.one) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
