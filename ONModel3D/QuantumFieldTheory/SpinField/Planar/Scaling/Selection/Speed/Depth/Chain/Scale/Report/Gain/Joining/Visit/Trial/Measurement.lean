module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Applied.Multiples
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Threshold

/-! Record the selected physical trial once so the detector, high sheets, comparison and route use exactly the same alphabet and weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

open Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Support)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (First Provides)
open Network.Flow (Spectrum)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned Comparisons)
open Radial.Magnetic.Actual.Bridge (TracedAdmits)
open scoped Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

open Chain.Scale.Cap.Physical (Layout CanChoose)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst reads_at_multiples)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.Spatial (Generates)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Selection.Letter.Period.Magnetic.Placement (loss)
open Network.Flow (Wide)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}


open Chain.Scale.Cap.Physical (CutWidths)
variable [Nonempty κ]

open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable
open Chain.Scale.Cap.Physical (Tolerances)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ

structure BaseTrial (L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀)
    (ω : CutWidths L.a σ) (θ₁ : Wide)
    (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] where
  positive : 0 < σ
  gap : Δ₀ + 4*σ < 3/2
  band : low Q Δ₀ (Δ₀+4*σ) = low Q Δ₀ Δ₀
  wider : ω.outer.val < θ₁.val
  cost : loss L.first.frame θ₁.val ≤ σ
  c : Spacing
  ψ : RealTest
  probe : Pack.Probe (Q.map fun x => c.val • x) ψ
  visits : (joint hν S p Q c).NeBot
  invariant : Invariant ψ
  e : Tag.Gain
  ξ : ℝ
  signal : 0 < ξ
  q : ℕ
  r : ℕ
  f : Piece.Row q r → RealTest
  R : Tag.Vector (Piece.Row q r) → Law A
  ε : ℝ
  d : ℝ
  h : Tag.Fits ν ε f R e d
  ρ : Group3 →* Equiv.Perm A
  adapted : Adapted f R ρ
  harmonic : HarmonicStart R
  cell : Cell (bits ρ) (rebase Q c (reader h ψ ξ))
  η : ℝ
  errors : Tolerances hν hS hp hw ε η
  budget : ε ≤ η
  positive_error : 0 < ε
  trace : TracedAdmits ν ε η
  θ : ℝ
  δ : ℝ
  τ : ℝ
  α : ℝ
  γ : ℝ
  tolerance : 0 < τ
  bound : τ ≤ θ/2
  depth : α ∈ Set.Ioc (0:ℝ) (1/2)
  bend : γ ∈ Set.Ioc (0:ℝ) (1/4)
  correct : Radial.Magnetic.Word.Magnet.Correct ν ψ e ξ (min τ (δ/2))
  active : Radial.Magnetic.Word.Restore.SiteData.SignedActive Q Δ₀
    (Chain.Scale.Report.Gain.Joining.Packet.probe Q c ψ) e ξ τ
  t : ℝ
  time : t ∈ Set.Ioc (0:ℝ) 1
  n : ℕ
  g : ↥(box n) → RealTest
  arranged : Arranged g
  outside : ∀ j x, 3/8 < ‖x‖ → g j x = 0
  D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)
  fourier : Trigonometric D
  support : Support ψ f g D
  approximate : ∃ B H χ, Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D
  start : ℝ
  start_pos : 0 < start
  margin : ℝ
  margin_pos : 0 < margin

structure MeasuredTrial (L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀)
    (ω : CutWidths L.a σ) (θ₁ : Wide) (hθ : θ₁.val ≤ 1/10)
    (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] (k : ℕ)
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)] extends BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A where
  index : 0 < k
  width_eq : width (tri (L.a*k)) = (3^L.a)^k
  evidence : Evidence hν hS p Q Δ₀ c h probe.interior ρ ξ θ δ τ α γ t g D η σ (tri (L.a*k))
  valid : Chain.Scale.Report.Gain.Joining.Packet.SignedValid Q Δ₀ c ψ (bits ρ) (reader h ψ ξ)
    (Lookup.channel ψ f g (tri (L.a*k)) ((width (tri (L.a*k)):ℝ)^Δ₀) D) τ
  v : Model Q Δ₀ (tri (L.a*k)) (A × Tag.Bits)
  s : Stationary v
  witness : Witness hν S p c h ψ ξ τ g t D ρ v
  entry_pos : 0 < entry v.system v.W 0 0
  W : Fields s.coordinates (Δ₀+2*σ)
  smooth : Available s.setup
  verified : Radial.Magnetic.Word.Survey.Verified v
  cubic : W.seed.Cubic
  seed : W.seed = Radial.Magnetic.Word.Seed.physical v witness.action entry_pos
  first : ReadsFirst L s W ω.outer
  chosen : Chosen (σ := σ) L s ρ ω.outer θ₁ hθ (rebase Q c (reader h ψ ξ)) start support
  secured : Spatial.Secured sp₀ support (rebase Q c (reader h ψ ξ)) margin_pos hν S p c h
    ξ τ t ρ σ s W (Evidence hν hS p Q Δ₀ c h probe.interior ρ ξ θ δ τ α γ t g D η σ)
  route : Route (A × Tag.Bits) (Word (A × Tag.Bits) (tri (L.a*k)))
  assembled : Chain.Scale.Report.Gain.Joining.Experiment.Assembled hν S p c v (reader h ψ ξ)
    (Lookup.letters hν S h ψ ξ g (tri (L.a*k)) ((width (tri (L.a*k)):ℝ)^Δ₀) t D)
    s.coordinates.detector ε η route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
