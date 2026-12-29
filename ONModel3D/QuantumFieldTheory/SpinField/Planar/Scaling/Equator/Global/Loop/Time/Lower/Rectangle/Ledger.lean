module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Copies
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Exterior

/-! The two packings use the same measured exterior bound and the
same physical rail charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Real
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse.Short (Boosts)
open UniqueCFT.Geometry.Wedge (Net)
open NonGaussian (betaChi)
open Plane (entropy)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {G : ℝ → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {l : Filter Light.Index} [l.NeBot] {s z : ℝ}

theorem ledger_of_reaches (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hz : StripLimit (entropy ν) t U s z) (hl : l ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N)) (hb : Boosts Ω N)
    (hPairs : Pairs Ω (planeNet N) (fun i => t i+s) l)
    (hReach : Reaches (entropy ν) (fun i => exp (t i+s)) U (probes Ω (planeNet N)))
    (r : RailSchedule N Ω 1) (v : Vacuum Ω) (hQuote : Scale.Quote r v G) :
    (Scale.ledger r v hQuote).Line z := by
  have ht' : Tendsto (fun i => t i+s) (U : Filter ℕ) atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  obtain ⟨C,hC,hE⟩ := physical_exterior ht' hl v.unit hm hPairs
  exact plane_line hν ht hz hReach (physical_detector r v hQuote hm hr hb hC hE)
    zero_lt_one (physical_copies v.unit v.finite hm hr hC hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
