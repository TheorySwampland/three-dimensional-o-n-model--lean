module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Read

/-! Select the short reading before choosing the physical model. All later witnesses for the same channel therefore use the prescribed width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ}
    {η θ : Wide} {k : ℕ}
    {σ ε : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3400000
set_option maxRecDepth 6144

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

open Chain.Scale.Cap.Physical (Coating)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.High.Reprice (Transport)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] [FiniteDimensional ℝ (low Q Δ 3)]
    {sp : Flow.Spectrum Q Δ}
    {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    (L : Chain.Scale.Cap.Physical.Layout hν S p₀ sp E q)
    {μ : Wide}

open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Chain.Lookup (Witness)
open Chain.Lookup.Symmetry.Interval.Leg (entry)

def Readable (μ : Wide) (σ : ℝ) (c : Spacing) (h : Tag.Fits ν ε f R e d₀)
    (ψ : RealTest) (ξ τ t : ℝ) (g : ↥(box n) → RealTest)
    (D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits))
    (ρ : Group3 →* Equiv.Perm A) (m : ℕ) : Prop :=
  ∀ (v : Model Q Δ m (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p₀ c h ψ ξ τ g t D ρ v)
    (ht : 0 < entry v.system v.W 0 0) (W : Fields s.coordinates (Δ+2*σ)),
    W.seed = Radial.Magnetic.Word.Seed.physical v hv.action ht → W.seed.Cubic →
      ReadsFirst L s W μ

variable {hθ : θ.val ≤ 1/10} {w : ℕ} {P₀ : Calibration.Stationary.Support ψ f g D}

theorem Picked.readable
    (hp : Picked L ρ hθ μ (rebase Q c (reader h ψ ξ)) c₁ σ P₀ (tri (L.a*w)))
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss L.first.frame θ.val ≤ σ)
    (hw : μ.val < θ.val) (hs₀ : IsRawField S) (hf₀ : p₀ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p₀) (hΔ : Δ < 1)
    (hT : Interval.Leg.Cell (bits ρ) (rebase Q c (reader h ψ ξ))) (hj : 0 < w) :
    Readable L μ σ c h ψ ξ τ t g D ρ (tri (L.a*w)) := by
  intro v s hv ht W hseed hcub
  exact Picked.reads L s W hp hv hs hl hw hs₀ hf₀ hQ hΔ hT.covariant ht hseed hcub hj
    ((width_tri _).trans (pow_mul _ _ _))

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
