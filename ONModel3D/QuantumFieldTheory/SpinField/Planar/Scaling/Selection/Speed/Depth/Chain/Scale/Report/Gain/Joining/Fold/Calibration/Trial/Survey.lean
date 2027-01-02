module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Before
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel

/-! Read an actual stationary base at each sampled detector zero directly from the scalar survey. -/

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


open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (generate)
open Letter.Period.Magnetic.Initial (Admissible)

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {ν : Collision.State} {S₀ : LatticeFamily} {g₀ : RealTest}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Reader A} {Z : Reference.Detector A X} {T : X → Reference.Table A}
    {d : ℝ} (e : X →L[ℝ] (Fin r → ℝ))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5120 in
theorem bases (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hc : u.seed.Cubic)
    (w : Letter.Period.Neutral s) (he : Outer v) (hi' : Inner v) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g₀ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g₀)
    (hΔ : 0 < Δ) (hd' : Δ < d) (ha : Admissible F η d)
    (Φ : Reference.Family v.K Z (fun z => fun i => g i (e z)) (fun _ => U)
      (fun z => Reference.line (generate (y.kernel (e z)))) T)
    (ht : Turns v.U.letter U) :
    ∀ᶠ z in 𝓝[{z | (fun i => g i (e z)) = 0}] (0:X),
      Reference.Realization v.K U (Reference.line (generate (y.kernel (e z)))) (T z) (Φ.field z) (Φ.letter z) ∧
      Spectrum.Base v.U.letter v.K (Φ.letter z) := by
  have hu : Tendsto e (𝓝 (0:X)) (𝓝 0) := by simpa using e.continuous.tendsto (0:X)
  have hp := hu.eventually (y.priced_at hi hg hΔ hd')
  have hcon := hu.eventually (y.conformal hi hg hc w he hi' hd hν hS hf hQ)
  have hsign := hu.eventually (y.signed_kernel hi hg)
  refine Packet.Signed.Restart.family_base (v := v) (k := fun z => y.kernel (e z))
    (d := fun z => y.exponent (e z)) Φ ht ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp] with z hz hpr μ hμ
    exact y.compact_moments ha (hpr hz) hμ
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hcon] with z hz hcon
    exact hcon hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hsign] with z hz hsign
  exact hsign hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
