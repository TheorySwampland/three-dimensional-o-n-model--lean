module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Support

/-! A uniform inverse sixth-power bound at every fixed order for the actual magnetic insertion on an arbitrary fixed union of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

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
    {F G : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} {h : Slot.Room F (1/3) η (F.ratio.val^3)}
    {S : F.Solvable τ N r o V} {x : (Fin r → ℝ) → Table.Map F.Tone}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (t : Grade.Gain F o) (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (hc : t.a*F.cost ≤ G.cost) (hη : η.val ≤ 1/2)
    (b : Station p w U hn φ ψ h S (t.down ∘ x) W)
    (d : Matrix κ κ (Jet ℂ n)) (hu : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a (M+1) ψ))

local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "I₁" => Insertion.Chain.field b.sheet.book F₁ b.sheet.dual d (Insertion.Chain.pulse K₁) F

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

include hx hb hc hη hu hl

theorem result (hp : G.period = F.period) (hlong : G.long = F.long)
    (heq : G.protect = F.protect) {u : ℝ} (hs : u ≤ 1)
    {β : Wide} (hβ : η.val ≤ β.val) (r₁ : ℝ) (X : Finset Site) (μ : Module.Dual ℝ (Jet ℂ n)) :
    ∃ L K : ℝ, 0 < L ∧ 0 ≤ K ∧ ∀ v : Fiber G u r₁ X, ∀ y : Volume.Space, L ≤ ‖y‖ →
      Acceleration.Start.Transfer.amount t.a v.val * ‖μ (I₁ v.val (WithLp.ofLp y))‖ ≤
        K * Slot.price G β.val v.val * (‖y‖⁻¹)^6 := by
  have h₀ : 2 ≤ F.protect := (by norm_num : (2:ℝ) ≤ 4096).trans h.fit.protect
  exact (station_decay t hx hb hc hη b d hu hl (ratios hp hlong) μ).support h₀ hp hlong heq
    hs hβ r₁ X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
