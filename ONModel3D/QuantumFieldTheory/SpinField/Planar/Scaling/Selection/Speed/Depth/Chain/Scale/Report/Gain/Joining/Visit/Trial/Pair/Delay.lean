module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Paired
import Mathlib.Tactic.NormNum

/-! Every registered trial of sufficient length has a large enough dyadic index. Its integral period is odd and bounded away from one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Chain.Scale.Report.Gain.Joining
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {σ : ℝ} {k k₀ M : ℕ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Calibration.Parent.Seed.Orbit.Quote (Spectrum.measured hν hS hp hw hQ)}

theorem Paired.ternary_base (a : x.Paired q M) :
    _root_.Odd (3^(L.a*a.previous):ℕ) ∧ 2 ≤ (3^(L.a*a.previous):ℕ) :=
  ⟨(show _root_.Odd (3:ℕ) from ⟨1,rfl⟩).pow,
    one_lt_pow₀ (by decide : 1 < (3:ℕ)) (Nat.mul_pos L.depth a.positive).ne'⟩

theorem Paired.dyadic (a : x.Paired q M) {n₀ : ℕ} (h : Dyadic.length n₀ ≤ a.B.j) :
    let B := a.pair.t.frame.ratio.val
    let n := Dyadic.index B
    let T := (2:ℝ)^n
    n₀ ≤ n ∧ 100 ≤ T ∧ T^32 ≤ B ∧ B ≤ T^64 := by
  have hp : 2 ≤ a.pair.t.frame.period := by
    rw [a.pair.t.period]
    exact_mod_cast a.ternary_base.2
  apply Dyadic.locate
  change (2:ℝ)^Dyadic.length n₀ ≤ a.pair.t.frame.period ^ a.pair.t.frame.long
  rw [a.pair.t.long]
  exact (pow_le_pow_right₀ one_le_two h).trans (pow_le_pow_left₀ zero_le_two hp _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
