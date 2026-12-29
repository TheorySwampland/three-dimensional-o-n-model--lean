module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement
import Mathlib.Tactic.Linarith

/-! The uniform strict enlargement comparison identifies the measured
rectangles with finite probes for the physical rail ledger. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Set Real
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse.Short (Boosts)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)
open NonGaussian (betaChi)
open Plane (entropy)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H} {G : ℝ → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {l : Filter Light.Index} [l.NeBot] {s z : ℝ}

theorem reaches_of_enlargement (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hPairs : Pairs Ω M t l) (he : Enlargement Ω M t l) :
    Reaches (entropy ν) (fun i => exp (t i)) U (probes Ω M) := by
  intro D hD θ hθ y hy
  obtain ⟨ω,hω,hs⟩ := sampled_lower hν t hD hθ hy
  let X := lineBox 0 (-D) (D^2) D
  let Y := lineBox 0 2 (D^2) D
  have hx : IsOpen X := isOpen_lineBox 0 (-D) (D^2) D
  have hX : UniqueCFT.Entropy.Sweep.Window X := ⟨hx.measurableSet,isBounded_lineBox 0 (-D) (D^2) D⟩
  have hy' : IsOpen Y := isOpen_lineBox 0 2 (D^2) D
  have hY : UniqueCFT.Entropy.Sweep.Window Y := ⟨hy'.measurableSet,isBounded_lineBox 0 2 (D^2) D⟩
  have hd : Disjoint (closure X) (closure Y) := parallel_closure D (D^2)
  have hf : FiniteInfo Ω (M X) (M Y) := hPairs.finite hl ht hΩ hx hX hy' hY hd
  have hu : y+1/2 ≤ mutualInfo Ω (M X) (M Y) := by
    by_contra! hh
    have ht' := he.upper hPairs hl ht hΩ hω (upper_window D θ) (lower_window D θ)
      hx hX hy' hY (upper_inside hD hθ) (lower_inside hD hθ) hd hh
    obtain ⟨j,hj,hj'⟩ := ((hs.filter_mono hl).and ht').exists
    exact hj.not_gt hj'
  have hv : y+1/4 < mutualInfo Ω (M X) (M Y) := by linarith only [hu]
  exact ⟨y+1/4,probes_of_lt hΩ hm hf hv,by linarith⟩

variable [TopologicalSpace.SeparableSpace H]

theorem ledger_of_enlargement (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hz : StripLimit (entropy ν) t U s z) (hl : l ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N)) (hb : Boosts Ω N)
    (hPairs : Pairs Ω (planeNet N) (fun i => t i+s) l)
    (he : Enlargement Ω (planeNet N) (fun i => t i+s) l)
    (r : RailSchedule N Ω 1) (v : Vacuum Ω) (hQuote : Scale.Quote r v G) :
    (Scale.ledger r v hQuote).Line z := by
  have ht' : Tendsto (fun i => t i+s) (U : Filter ℕ) atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  exact ledger_of_reaches hν ht hz hl hm hr hb hPairs
    (reaches_of_enlargement hν ht' hl v.unit hm hPairs he) r v hQuote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
