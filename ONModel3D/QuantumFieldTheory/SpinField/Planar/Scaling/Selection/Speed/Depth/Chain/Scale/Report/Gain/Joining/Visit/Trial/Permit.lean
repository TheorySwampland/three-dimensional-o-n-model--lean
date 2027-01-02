module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Measurement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! The same supporting event supplies a first chart and an assembled visit on every later multiple, even after the model is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial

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

open Chain.Scale.Report.Gain.Joining.Packet (SignedValid)
open Chain.Scale.Report.Gain.Joining.Experiment (Assembled)

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    (b : BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A)

local notation "aux₀" => Evidence hν hS p Q Δ₀ b.c b.h b.probe.interior b.ρ b.ξ
  b.θ b.δ b.τ b.α b.γ b.t b.g b.D b.η σ
local notation "T₀" => reader b.h b.ψ b.ξ
local notation "m₀" => tri (L.a*k)
local notation "Δ₁" => ((width m₀:ℝ)^Δ₀)

structure Permits (hθ : θ₁.val ≤ 1/10) (k : ℕ) : Prop where
  index : 0 < k
  evidence : aux₀ (tri (L.a*k))
  valid : SignedValid Q Δ₀ b.c b.ψ (bits b.ρ) T₀ (Lookup.channel b.ψ b.f b.g (tri (L.a*k)) ((width (tri (L.a*k)):ℝ)^Δ₀) b.D) b.τ
  supports : ∀ (v : Model Q Δ₀ (tri (L.a*k)) (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p b.c b.h b.ψ b.ξ b.τ b.g b.t b.D b.ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (W : Fields s.coordinates (Δ₀+2*σ)),
    W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ → W.seed.Cubic →
    ReadsFirst L s W ω.outer ∧
    Chosen (σ := σ) L s b.ρ ω.outer θ₁ hθ (rebase Q b.c T₀) b.start b.support ∧
    Spatial.Secured sp₀ b.support (rebase Q b.c T₀) b.margin_pos hν S p b.c b.h
      b.ξ b.τ b.t b.ρ σ s W aux₀ ∧
    ∃ route : Route (A × Tag.Bits) (Word (A × Tag.Bits) (tri (L.a*k))),
      Assembled hν S p b.c v T₀ (Lookup.letters hν S b.h b.ψ b.ξ b.g (tri (L.a*k)) ((width (tri (L.a*k)):ℝ)^Δ₀) b.t b.D)
        s.coordinates.detector b.ε b.η route

variable {b}

def Permits.select (h : b.Permits hθ k) (v : Model Q Δ₀ m₀ (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p b.c b.h b.ψ b.ξ b.τ b.g b.t b.D b.ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (W : Fields s.coordinates (Δ₀+2*σ))
    (ha : Available s.setup) (hverified : Radial.Magnetic.Word.Survey.Verified v)
    (hcubic : W.seed.Cubic) (hseed : W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀) :
    MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k :=
  let u := h.supports v s hv hp₀ W hseed hcubic
  ⟨b,h.index,(width_tri _).trans (pow_mul _ _ _),h.evidence,h.valid,
    v,s,hv,hp₀,W,ha,hverified,hcubic,hseed,u.1,u.2.1,u.2.2.1,u.2.2.2.choose,u.2.2.2.choose_spec⟩

omit [Nonempty κ] in
theorem Permits.first (h : b.Permits hθ k) :
    ∃ x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k, x.toBaseTrial = b := by
  obtain ⟨v,s,hv,hp₀,W,hsm,hver,hcu,hseed⟩ := h.evidence.2.2.2.2.2
  exact ⟨h.select v s hv hp₀ W hsm hver hcu hseed,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial
end
