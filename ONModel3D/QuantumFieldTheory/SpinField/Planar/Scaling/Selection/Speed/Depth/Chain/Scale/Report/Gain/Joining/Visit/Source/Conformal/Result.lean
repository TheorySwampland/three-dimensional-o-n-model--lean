module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Geometry.Primary

/-! The stationary real kernel obeys all finite primary laws at all separated configurations in a common neighborhood. -/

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

set_option maxHeartbeats 1400000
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

variable {y}

theorem Tracks.conformal (h : y.Tracks ξ) (hc : u.seed.Cubic)
    (w : Letter.Period.Neutral s) (he : Outer v) (hi : Inner v) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g₀ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g₀) :
    Critical.Interaction.Conformal (y.kernel ξ) (y.exponent ξ) := by
  apply Kelvin.Moves.conformal
  exact ⟨fun _ k _ hx b _ ht => h.similarity k hx b ht,
    fun _ k _ hx => h.cube k hc hx Kelvin.mirror,
    fun _ k _ hx b hz hb => h.reciprocal_shift k w he hi hd hν hS hf hQ hx b hz hb⟩

variable (y)

theorem conformal (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hc : u.seed.Cubic)
    (w : Letter.Period.Neutral s) (he : Outer v) (hi' : Inner v) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g₀ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g₀) :
    ∀ᶠ ξ in 𝓝 0, (fun i => g i ξ) = 0 →
      Critical.Interaction.Conformal (y.kernel ξ) (y.exponent ξ) :=
  (y.tracks hi hg).mono fun _ ht hz => (ht hz).conformal hc w he hi' hd hν hS hf hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
