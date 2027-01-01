module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Geometry.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Quotient

/-! The translated inverted readings on a real stationary parameter are the common values of the separated jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

open QFTInfra.Foundation (Point Config)
open Mark (moment)
open Short.Free (Fields)
open Letter.Period.Separated (Quotient project)

variable {n : ℕ} {ξ : Fin r → ℝ} (c : Fin n → Fin 2)
    {x : Config 2 n} (d : Fin n → Spacing)

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Axis.Mixed (reciprocalMoment separated_reciprocal)
open Axis.Mixed.Moving (translated)
open Stress.Geometry (radius_pos)
open Stress.Insertion.Radial (inv_injective)
open QFTInfra.Foundation (radius)
open QFTInfra.CFT (inversion)
open Critical.Interaction (Kernel)

variable {ν : Collision.State} {S₀ : LatticeFamily} {g₀ : RealTest}

def weight (x : Point 2) (hx : x ≠ 0) : Spacing :=
  ⟨(radius x ^ 2)⁻¹,inv_pos.mpr (pow_pos (radius_pos hx) _)⟩

variable {y} (u)

theorem reciprocal_jet (M : ℕ) (hx : Function.Injective x) (h₀ : ∀ i, x i ≠ 0) :
    moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) (weightedWord c (inversion ∘ x) (fun i => weight (x i) (h₀ i))) =
      project a.drift M (u.norm M)^n * project a.drift M
        (reciprocalMoment a M u.spectrum u.seed u.ratio c x) := by
  rw [jet_weighted (u := u) c _ M (Stress.Insertion.Radial.inv_injective.comp hx)]
  rfl

variable {u}

theorem Tracks.reciprocal_shift (h : y.Tracks ξ)
    (w : Letter.Period.Neutral s) (he : Outer v) (hi : Inner v) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g₀ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g₀) (hx : Function.Injective x)
    (b : Point 2) (h₀ : ∀ i, x i ≠ 0) (hb : ∀ i, x i + b ≠ 0) :
    reciprocal (y.kernel ξ) (y.exponent ξ) c (fun i => x i + b) =
      reciprocal (y.kernel ξ) (y.exponent ξ) c x := by
  let z := translated x b
  have hz : Function.Injective z := fun _ _ he => hx (add_right_cancel he)
  let d := fun i => weight (x i) (h₀ i)
  let e := fun i => weight (z i) (hb i)
  have hh := h (weightedWord c (inversion ∘ z) e) (weightedWord c (inversion ∘ x) d)
    ⟨fun _ => rfl,Stress.Insertion.Radial.inv_injective.comp hz⟩ ⟨fun _ => rfl,Stress.Insertion.Radial.inv_injective.comp hx⟩
    (fun M => by
      rw [reciprocal_jet (u := u) c M hz hb,reciprocal_jet (u := u) c M hx h₀,
        separated_reciprocal u.prepared M w he hi u.positive.le hd hν hS hf hQ c x hx b h₀ hb])
  rw [y.standard_weighted c e (Stress.Insertion.Radial.inv_injective.comp hz),y.standard_weighted c d
    (Stress.Insertion.Radial.inv_injective.comp hx)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
