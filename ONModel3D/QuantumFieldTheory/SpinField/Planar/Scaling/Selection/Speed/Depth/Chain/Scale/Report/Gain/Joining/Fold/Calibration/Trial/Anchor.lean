module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Witness

/-! Select the enlarged measured trial on the anchored coordinates and keep its actual channel in the armed block. -/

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

set_option maxHeartbeats 1200000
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


open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored BaseTest FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit (ArmedBlock)
open Chain.Scale.Cap.Physical (Design)
open Network Network.Flow
open Network.Eliminate (Label)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Network.Flow.Slot (Mass scale)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)

local notation "m₀" => tri (L.a*k)
local notation "K₀" => Lookup.channel b.ψ b.f b.g m₀ ((width m₀:ℝ)^Δ₀) b.D
local notation "hi₀" => Lookup.interior b.ψ b.f b.g m₀ ((width m₀:ℝ)^Δ₀) b.D

variable {b}

omit [Nonempty κ] in
theorem Permits.armed {κ' ι' : Type} [Fintype κ'] [Fintype ι'] [MeasurableSpace κ'] [MeasurableSpace ι']
    [DiscreteMeasurableSpace κ'] [DiscreteMeasurableSpace ι']
    {p' P d u : ℝ} [FiniteDimensional ℝ (low Q Δ₀ p')] [FiniteDimensional ℝ (low Q Δ₀ P)]
    {e : OrthonormalBasis κ' ℝ (low Q Δ₀ P)}
    {q : OrthonormalBasis ι' ℝ (sector (sp₀).system (sp₀).orthogonal P)} {r : ℕ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen (sp₀).system (sp₀).orthogonal 3)}
    {r₀ r₁ L₁ price : ℝ} {β l : ℕ} {c₀ : κ' → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ' → Mobius.Table.Outside →₀ ℝ}
    {t : Grade.Template sp₀ e q y r₀ r₁ L₁ β l c₀ d₀ price}
    {η₀ μ θ : Wide} {X : Supply κ' Q Δ₀ p' d u η₀}
    {J : Transport t.result.valid t.result.bound t.gain X}
    {hv : μ.val < θ.val} {ht : θ.val ≤ 1/10} {hg : Supply.Gap σ Q Δ₀ d}
    {Y : A × Tag.Bits → Mass X.F u} {T : ℝ} {hT : 0 < T}
    {ℓ a k₀ M j i n : ℕ} {δ H a₀ v₀ l₀ b₀ C D cost : ℝ}
    {L₀ : Calibration.Parent.Length X.F u (scale X.F ℓ).val δ}
    {g : Acceleration.Cluster.Scheme X.F u (scale X.F ℓ).val H δ m₀ a}
    (h : b.Permits hθ k)
    (hA : Anchored t J hν S p b.c b.h b.ψ b.ξ b.τ b.g b.t b.D b.ρ σ m₀)
    (ha : ArmedBlock t J hv ht hg Y b.ρ b.margin_pos hT k₀ M a₀ v₀ l₀ b₀ L₀ g j i n C D cost K₀ hi₀) :
    ∃ (v : Model Q Δ₀ m₀ (A × Tag.Bits)) (s : Stationary v)
      (h₁ : Witness hν S p b.c b.h b.ψ b.ξ b.τ b.g b.t b.D b.ρ v)
      (h₂ : 0 < entry v.system v.W 0 0) (z : Design v y) (W : Fields z.coordinates (Δ₀+2*σ))
      (h₃ : Radial.Magnetic.Word.Survey.Verified v) (h₄ : W.seed.Cubic)
      (h₅ : W.seed = Radial.Magnetic.Word.Seed.physical v h₁.action h₂),
      let x := h.select v (z.packet s.inner s.outer) h₁ h₂ W z.available h₃ h₄ h₅
      x.toBaseTrial = b ∧ x.v.K = K₀ ∧ x.s.setup.orthonormalBasis = y ∧
      BaseTest X ∧ FieldFamily t J x.W ∧
      ArmedBlock t J hv ht hg Y b.ρ b.margin_pos hT k₀ M a₀ v₀ l₀ b₀ L₀ g j i n C D cost
        x.v.K x.v.interior := by
  obtain ⟨v,s,h₁,h₂,z,W,_,hk,h₃,h₄,h₅,hy,hb,hf⟩ := hA
  have he (K : Channel (width m₀) (A × Tag.Bits)) (hc : Meet.Mixing.Interior K)
      (hke : K = K₀) :
      ArmedBlock t J hv ht hg Y b.ρ b.margin_pos hT k₀ M a₀ v₀ l₀ b₀ L₀ g j i n C D cost K hc := by
    subst K
    exact ha
  exact ⟨v,s,h₁,h₂,z,W,h₃,h₄,h₅,rfl,hk,hy,hb,hf,he v.K v.interior hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial
end
