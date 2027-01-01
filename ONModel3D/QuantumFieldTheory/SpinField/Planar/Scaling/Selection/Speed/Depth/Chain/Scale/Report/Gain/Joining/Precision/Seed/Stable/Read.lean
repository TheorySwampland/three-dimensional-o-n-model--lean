module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Enter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Short

/-! The first physical detector reads the measured short template selected before the alphabet. -/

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
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {k : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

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
    {μ : Wide} {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Chain.Lookup (Witness)
open MvPowerSeries
open Flow.Slot (table)
open Letter.Packet.Field.Symmetry (Covariant)

variable {P₀ : Calibration.Stationary.Support ψ f g D}
    {hθ : θ.val ≤ 1/10} {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (s : Stationary v) (W : Fields s.coordinates (Δ+2*σ))
local notation "μ₀" => Chain.Scale.Cap.Physical.Template.withPoint (L.first.template s.setup.orthonormalBasis)
local notation "Series" => MvPowerSeries (Fin s.rank) ℝ

set_option maxHeartbeats 3800000 in
theorem Picked.reads
    (hp : Picked L ρ hθ μ (rebase Q c (reader h ψ ξ)) c₁ σ P₀ m)
    (hv : Witness hν S p₀ c h ψ ξ τ g t D ρ v)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss L.first.frame θ.val ≤ σ)
    (hw : μ.val < θ.val)
    (hs₀ : IsRawField S) (hf₀ : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀) (hΔ : Δ < 1)
    (hcov : Letter.Packet.Field.Symmetry.Covariant (bits ρ) (rebase Q c (reader h ψ ξ)))
    (ht : 0 < Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0)
    (hseed : W.seed = Speed.Depth.Radial.Magnetic.Word.Seed.physical v hv.action ht)
    (hcub : W.seed.Cubic)
    {l : ℕ} (hj : 0 < l) (hpow : width m = (3^L.a)^l) :
    ReadsFirst L s W μ := by
  obtain ⟨b,hb,z,X,J,G,hg,Y,D₀,Y₀,hf,hr,hu⟩ := Picked.enter L s W hp hv
  refine ⟨D₀,Y₀,hf.dual,hf.words,hf.base,?_⟩
  have hperiod : X.F.period = (3:ℝ)^L.a := by
    rw [J.period,z.template.period,Nat.cast_pow,Nat.cast_ofNat]
  have hB : X.F.ratio.val^l = (width m:ℝ) := by
    change (X.F.period ^ X.F.long)^l = _
    rw [hperiod,J.long,z.template.long,pow_one,hpow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hσ : Δ+2*σ ≤ 3 := by linarith only [hg.positive,hs]
  have hθ₀ := lt_of_le_of_lt μ.nonneg hw
  have ht₀ := FieldPrint.short z.template J W hf z.range.left hg hσ hj hB one_pos hv.action hθ
    hr hcov hv.approach hs (coating_loss L z J hl) hθ₀ hν hs₀ hf₀ hQ hΔ s.outer s.inner
    s.neutral ht hseed hcub c₁ hperiod hb.1 z.wide hu
  exact ⟨ht₀,ht₀.detector⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
