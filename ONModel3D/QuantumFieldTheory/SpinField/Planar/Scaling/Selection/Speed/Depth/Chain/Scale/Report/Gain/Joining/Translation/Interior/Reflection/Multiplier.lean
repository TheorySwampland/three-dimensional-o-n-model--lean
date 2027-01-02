module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Reading

/-! Use the same measured two-point functions at every order. Their product with the dual entry absorbs the entire leg multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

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
    (b : Station p w U hn φ ψ h S ξ W)
    {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hψ : Acceleration.Start.Realization.Probe.Sampled γ ψ)
    {O : Flow.Family} {x y : Point 2} {σ : Spacing}

open Network.Flow.Mark (Book)
open Network.Flow.Room (Proper)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Short (locations)
open Acceleration.Start.Realization
open Acceleration.Start.Realization.Response (Matches)
open Acceleration.Start.Contact (raw)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η ξ
local notation "r₀" => raw F o η (ξ ∘ γ)

set_option maxHeartbeats 3100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

variable (ht : Units F O x σ) (ho : Proper F O)

include b hγ h₀ hψ ht ho

theorem pair_match (l : Fin O.1) :
    Matches (pairCurve η o ξ γ h.fit ht l)
      (multiplier χ (QFTInfra.Foundation.radius (locations O l - x)) (O.2 l).first σ.val) := by
  have hs : U.Scales (M+1) Φ :=
    Recovery.Local.Link.scales U (hn.trans (Nat.le_succ M)) (Selection.Return.Local.Response.lower a (M+1) ψ)
  have hd := moment_curve b hγ h₀ hψ ht.base (Network.Flow.Frame.couple_plain _ _)
  rw [U.couple (M+1) Φ hs] at hd
  exact read_multiplier (U.character (M+1) Φ)
    (zero_lt_one.trans (ht.pole.positive h.fit.pos l)) σ.property
    (moment_curve b hγ h₀ hψ (ht.pair h.fit.one ho l) (pair_plain _ _ _)) hd
    (U.pair_read (M+1) Φ hs (separation ht h.fit.pos l) (depth O l) σ)

theorem curve (i j : κ) :
    Matches (multiplierCurve η ξ γ S h.fit ht i j)
      (factor χ O x σ * Book.entry D₁ i j) :=
  product (pair_match b hγ h₀ hψ ht ho) (dual_curve b hγ h₀ hψ i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
