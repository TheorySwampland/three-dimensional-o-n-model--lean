module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Support
import Mathlib.Tactic.Linarith

/-! Use the same growth bound for the stationary insertion on every permitted ray, at any requested order. -/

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

include hx hb hγ h₀ hv hψ hl hu hr in
theorem station_bound
    (hz : ∀ j, Probe.jet n (fun t => v₀ i t j) = (T₁) j) :
    ExteriorBound F G η t.a (Joining.Translation.Interior.Exterior.margin F N Y.R)
      (growth Y.K Y.C Y.H ^ n * coefficientCost F G N η Y.R Y.B Y.C Y.A)
      (fun w y => top n (I₁ w y)) := by
  have hφ : Probe.Sampled (γ i) φ := sampled_lower b hψ
  have hmatch : ∀ w q, Probe.jet n (place t η (x := x) S (γ i) (v₀ i) w q) = P₁ (w,q) :=
    place_match t η hx hb hγ h₀ hv S hn hφ hz
  have ht := apply_catalog b hγ h₀ hψ hl hu (Y.catalog i) hmatch
  have hη : η.val ≤ 1/2 := h.width.trans (by norm_num)
  intro w q hw hq y hy
  exact measured_bound t η hx hb hγ h₀ hv hr S hn hφ hz 0 (Chain.pulse K₁)
    (b.actual 0 hl) (Y.source i) hη (zero_le_one.trans Y.hK) Y.hB Y.hC (Y.word i)
    Y.hA (zero_le_one.trans Y.hH) ht (b.covariant hl) hw hq hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
