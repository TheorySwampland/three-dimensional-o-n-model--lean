module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Column

/-! Equality on every finite real arc gives the translated inversion law in the separated stationary quotient, including zero and one insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response
open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer Inner)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open UniqueCFT.Rigidity.Ward (flow)
open MvPowerSeries Finset
open Band (Spectrum)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open Letter.Period.Magnetic.Short (Cloud region)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_pos)
open Moving (translated heights inverted carried)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {M n q : ℕ} {he : Outer v} {z : Level s he 3} {p : Projection z}
    {w : Letter.Period.Neutral s} {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} (hp : Prepared a V f t α)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}

local notation "Y" => labels p w (label V f)
local notation "Φ" => Pair.jetRead a M φ
local notation "β" => (width m:ℝ)

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open NonGaussian (betaChi)

variable {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}

include hp

theorem arc_reciprocal (h : Laws p w V f t φ)
    (k : Fin q → Fin 2) (x : Cloud q) (hx : Function.Injective x)
    (b : Point 2) (h₀ : ∀ i, x i ≠ 0) (hb : ∀ i, x i + b ≠ 0) :
    Φ (reciprocalMoment a M V f t k (translated x b)) =
      Φ (reciprocalMoment a M V f t k x) := by
  match q with
  | 0 => rw [show translated x b = x from Subsingleton.elim ..]
  | 1 => rw [reciprocalMoment,reciprocalMoment,single_zero hp,single_zero hp,mul_zero,mul_zero]
  | q+2 => exact reciprocal_many hp h k x hx b h₀ hb

theorem separated_reciprocal (M : ℕ) (w : Letter.Period.Neutral s)
    (he : Outer v) (hi : Inner v) (hΔ : 0 ≤ Δ) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g)
    (k : Fin q → Fin 2) (x : Cloud q) (hx : Function.Injective x)
    (b : Point 2) (h₀ : ∀ i, x i ≠ 0) (hb : ∀ i, x i + b ≠ 0) :
    Letter.Period.Separated.project a.drift M
      (reciprocalMoment a M V f t k (translated x b)) =
    Letter.Period.Separated.project a.drift M (reciprocalMoment a M V f t k x) := by
  obtain ⟨z,⟨p⟩⟩ := resolution s he hi 3 le_rfl
  refine Letter.Period.Separated.ext fun n hn φ => Subtype.ext ?_
  exact arc_reciprocal hp (arc_laws hp p w hΔ hd hν hS hf hQ n hn φ) k x hx b h₀ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
