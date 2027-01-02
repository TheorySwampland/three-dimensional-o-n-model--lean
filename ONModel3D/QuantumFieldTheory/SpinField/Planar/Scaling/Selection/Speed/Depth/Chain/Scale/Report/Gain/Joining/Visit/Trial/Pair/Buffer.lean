module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Buffer

/-! The later quotation may depend on the very buffer measured on the earlier trial. Select it from the candidate ratio and recover it unchanged at the actual template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit (weakQuote outerProtection preWeak)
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

local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A

variable {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀}
    {q : Calibration.Parent.Seed.Orbit.Quote (Spectrum.measured hν hS hp hw hQ)}

open Seed.Cap.Occupied.Quote (Demand)
open Radial.Magnetic.Word.Restore.Product (earlierRate)

variable {H χ c fee C₀ v₀ μ₁ gap S₀ : ℝ} {K₀ : ℕ} {θ : Wide}
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}


variable {α : ℝ} (v : x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀)

def Ledger.surcharge (v : x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀)
    (P : ∀ {T : ℝ}, v.initial.Buffer T α → Demand sp₀) : Demand sp₀ :=
  fun t d u U =>
    let T := (2:ℝ)^Dyadic.index t.frame.ratio.val
    if h : ∃ β : v.initial.Buffer T α, β.ρ ≤ T^(-(128*d+1024)) then
      P (Classical.choose h) t d u U
    else 1

theorem Ledger.collected (P : ∀ {T : ℝ}, v.initial.Buffer T α → Demand sp₀)
    (a : x.Paired q 1026) (r : a.Authority)
    (h : ∃ β : v.initial.Buffer ((2:ℝ)^Dyadic.index a.pair.t.frame.ratio.val) α,
      β.ρ ≤ ((2:ℝ)^Dyadic.index a.pair.t.frame.ratio.val)^(-(128*a.B.d+1024)))
    (hc : v.surcharge P a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) *
      v.square.price ≤ r.m.cost) :
    ∃ β : v.initial.Buffer ((2:ℝ)^Dyadic.index a.pair.t.frame.ratio.val) α,
      β.ρ ≤ ((2:ℝ)^Dyadic.index a.pair.t.frame.ratio.val)^(-(128*a.B.d+1024)) ∧
      P β a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) *
        v.square.price ≤ r.m.cost := by
  simp only [surcharge,dite_eq_left h] at hc
  exact ⟨Classical.choose h,Classical.choose_spec h,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
