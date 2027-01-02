module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Locus

/-! Read the law, the base and the physical signed stamp at one and the same point on every stationary analytic lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Critical NonGaussian Stress
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Cap.Physical (Layout)
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart finite_chart)
open Precision.Seed.Bare.Rooted.Stable (ReadsFirst)
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p₀ : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (L : Layout hν S p₀ sp e q) (s : Chain.Scale.Cap.Physical.Stationary v)
    {σ : ℝ} (W : Fields s.coordinates (Δ+2*σ))
    {η μ θ : Wide} {k : ℕ}
    {κ₁ ι₁ : Type} [Fintype κ₁] [Fintype ι₁]
    [MeasurableSpace κ₁] [DiscreteMeasurableSpace κ₁]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    {p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ P)] [FiniteDimensional ℝ (low Q Δ p)]
    {e₁ : OrthonormalBasis κ₁ ℝ (low Q Δ P)}
    {q₁ : OrthonormalBasis ι₁ ℝ (sector sp.system sp.orthogonal P)}
    {r₀ r₁ price : ℝ} {β j : ℕ} {c₀ : κ₁ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ₁ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e₁ q₁ s.setup.orthonormalBasis r₀ r₁ L.A β j c₀ d₀ price)

local notation "R₀" => MvPowerSeries (Fin s.rank) ℝ
local notation "f₀" => Chain.Scale.Cap.Physical.Template.withPoint
  (L.first.template s.setup.orthonormalBasis)

variable (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (ha : Selection.Return.Local.Smooth.Available s.setup)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^L.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (hβ : β = width m) (ht : t.spacious) (hp₁ : t.PointRows)
    {D : Module.End (MvPowerSeries (Fin s.rank) ℝ) (κ₁ → MvPowerSeries (Fin s.rank) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin s.rank) ℝ}
    (hF : FieldPrint t W D Y)


open High (Supply)
open High.Reprice (Transport)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation

variable {ξ : Wide} {X : Supply κ₁ Q Δ p d u ξ}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀) {τ : Type} [Fintype τ] {g : τ → (Fin s.rank → ℝ) → ℝ}

open Letter.Period.Magnetic.Print (scaled)


open Reference
open Spherical.Moment (generate)
open Letter.Period.Magnetic.Initial (Admissible)
variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Reader (A × Tag.Bits)} {Z₀ : Reference.Detector (A × Tag.Bits) E}
    {T : E → Reference.Table (A × Tag.Bits)} {d₁ : ℝ} (dc : E →L[ℝ] (Fin s.rank → ℝ))

omit [Nonempty κ] in
include hS hp hQ hc hF in
theorem paired_locus (hμ : μ.val ≤ 1/10)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {x : (Fin s.rank → ℝ) → Table.Map t.frame.Tone}
    (hx : ∀ n, FieldChart t J W D Y n μ x)
    (hΔ : 0 < Δ) (hd : Δ < d₁) (ha₀ : Letter.Period.Magnetic.Initial.Admissible F₀ η₀ d₁)
    (Φ : Reference.Family v.K Z₀ (fun z i => g i (dc z)) (fun _ => U)
      (fun z => Reference.line (generate (V.kernel (dc z)))) T)
    (ht : Turns v.U.letter U)
    {ι' : Type} [Fintype ι'] (π : (ι' → ℝ) → E) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ a : Experiment.Direction (fun z i => g i (dc z)) π,
      let z := π (b • a.val)
      let w := dc z
      (Reference.Realization v.K U (Reference.line (generate (V.kernel w))) (T z)
          (Φ.field z) (Φ.letter z) ∧ Joining.Spectrum.Base v.U.letter v.K (Φ.letter z)) ∧
      Nonempty (Token t (X.atWidth μ hμ) (J.move (x w)) (x w) (V.kernel w) (V.exponent w)) ∧
        Spherical.Moment.Signed (V.kernel w) := by
  have hb := V.bases dc hi hg hc s.neutral s.outer s.inner sp.small hν hS hp hQ hΔ hd ha₀ Φ ht
  have hw := locus L s W t hS hp hQ hc hF J V hμ hi hg hx
  have hdc : Tendsto dc (𝓝 (0:E)) (𝓝 0) := by simpa using dc.continuous.tendsto (0:E)
  have hs' : ∀ᶠ z in 𝓝[{z | (fun j => g j (dc z)) = 0}] (0:E),
      Nonempty (Token t (X.atWidth μ hμ) (J.move (x (dc z))) (x (dc z))
        (V.kernel (dc z)) (V.exponent (dc z))) ∧ Spherical.Moment.Signed (V.kernel (dc z)) := by
    refine eventually_nhdsWithin_iff.mpr ?_
    exact hdc.eventually (eventually_nhdsWithin_iff.mp hw)
  exact Experiment.Direction.near (φ := fun z i => g i (dc z))
    (fun i => (hg i).comp_of_eq (dc.analyticAt _) (map_zero _)) hπ hz (hb.and hs')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
