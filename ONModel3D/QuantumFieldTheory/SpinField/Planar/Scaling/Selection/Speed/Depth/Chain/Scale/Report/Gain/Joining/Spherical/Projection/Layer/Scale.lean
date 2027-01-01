module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Gauge
import Mathlib.Tactic.Positivity

/-! Evaluate the odd normalization using the same printed gauge
as the graph transfer. The neighborhood is chosen after fixing
the length of the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass dimension)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)

namespace Channel

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

open Coordinate

def factor (n : ℕ) (v : Table.Map X.F.Tone) :=
  (X.F.ratio.val^n)^(-(3-dimension X.o η v))

theorem positive (n : ℕ) (v : Table.Map X.F.Tone) : 0 < factor X n v :=
  Real.rpow_pos_of_pos (pow_pos X.F.ratio.property _) _

theorem near (n : ℕ) :
    ∀ᶠ v in 𝓝 X.base, factor X n v * (X.F.ratio.val^n)^(3-Δ) ∈ Set.Icc (1/2 : ℝ) 2 := by
  have ht : Tendsto (fun v => 3 - dimension X.o η v) (𝓝 X.base) (𝓝 (3-Δ)) := by
    have hu := X.gauge.dimension_analytic.continuousAt.tendsto
    rw [X.gauge.height] at hu
    exact hu.const_sub _
  exact ht.eventually (First.factor (pow_pos X.F.ratio.property n))

variable [FiniteDimensional ℝ (low Q Δ Δ)]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Projection.Section (Mass X.F u) V)

abbrev readOdd := (First.small s hp).pull.comp (First.graphRead s hp X a)
abbrev repOdd := (First.graphInsert s hp X a).comp (First.small s hp).push

def moveOdd (n : ℕ) (v : Table.Map X.F.Tone) (z : Point 2) :=
  factor X n v • First.step X a n v z

theorem odd (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    (hf : a.Fits (First.off s hp) X.m.Q) :
    ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ᶠ v in 𝓝 X.base,
      ∀ b : ℕ, (b:ℝ) = X.F.ratio.val^n →
        Tower.Realizes b (3+4*θ) c C (readOdd X s hp a) (repOdd X s hp a) (moveOdd X a n v) := by
  have he : (-1:ℝ)^2 = 1 := by norm_num
  obtain ⟨hl,hr⟩ := Signed.Data.projection_norm (Coordinate.normal s hp) he
  obtain ⟨c,hc,K,hK,hw⟩ := Band.sector X a (First.off s hp) hu hd hf hl hr
    (preserved s hp X he)
  refine ⟨c,hc,First.oddFee s hp X a K,one_le_two.trans (le_max_left ..),?_⟩
  filter_upwards [hw] with n hn
  filter_upwards [hn,near X n] with v hv hnear b hb
  obtain ⟨L,⟨w⟩⟩ := hv
  exact First.kernel s hp X a hΔ hg hγ hf hK w hb (positive X n v) hnear

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
