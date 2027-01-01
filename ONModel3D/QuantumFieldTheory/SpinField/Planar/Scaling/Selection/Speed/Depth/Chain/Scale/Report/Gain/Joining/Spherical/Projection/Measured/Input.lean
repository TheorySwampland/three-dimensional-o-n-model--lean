module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Physical

/-! Substitute the measured microscopic column in the same
ordinary course. Its radial normalization has already been
absorbed in the section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

open Footprint
open Registration

variable {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {t : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X t}
    (j : SeedPair M s f μ₀)

local notation "Z" => Table.Map X.F.Tone

def input (v : Z) := j.ordinary (dimension X.o η v)

theorem start : Tendsto (input X s j) (𝓝 X.base) (𝓝 (j.ordinary Δ)) := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  exact j.ordinary_analytic.continuousAt.tendsto.comp ht

theorem micro_limit {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (b : Projection.Section (low Q Δ p) J) :
    Tendsto (fun v => micro X o b (input X s j v)) (𝓝 X.base)
      (𝓝 (micro X o b (j.ordinary Δ))) := by
  let A : (U →L[ℝ] E) →L[ℝ] (J →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ J E W o.pull).comp
      ((ContinuousLinearMap.compL ℝ J U E).flip b.push)
  exact (A.continuous.tendsto _).comp (start X s j)

def positive : Tower.Course Z (evenSpace s hp) W :=
  { background X s hp f a o with j := fun v => micro X o (evenBand s hp) (input X s j v) }

theorem positive_printed (hd : 3 < d) (hu : p ≤ 3) (hn : (n:ℝ) = B)
    (g : Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q) :
    (positive X s hp a o j).Printed X.base n d := by
  have hw := background_printed X s hp f a o hd hu hn g hf
  refine ⟨⟨_,micro_limit X s o j (evenBand s hp),?_⟩,hw.2⟩
  intro y
  let b := evenBand s hp
  change a.read b X.m.Q (a.pull (o.push (o.pull (j.ordinary Δ (b.push y))))) = y
  rw [g.absorb,hf.lift,j.ordinary_base,b.identity]

variable [FiniteDimensional ℝ (low Q Δ Δ)]

def magnetic : Tower.Course Z (First.first s hp) V :=
  { response X s hp f a with
    j := fun v => restricted X a (First.off s hp) (First.small s hp) (input X s j v) }

theorem magnetic_printed (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d) (hn : (n:ℝ) = B)
    (hf : a.Fits (First.off s hp) X.m.Q) :
    (magnetic X s hp a j).Printed X.base n (3+4*θ) := by
  have hw := response_printed X s hp f a hd hu hΔ hg hγ hn hf
  let b := First.off s hp
  let p₀ := First.small s hp
  refine ⟨⟨restricted X a b p₀ (j.ordinary Δ),?_,?_⟩,hw.2⟩
  · exact (((ContinuousLinearMap.compL ℝ (First.first s hp) (First.odd s hp) V).flip
      p₀.push).continuous.tendsto _).comp (micro_limit X s a j b)
  intro y
  change p₀.pull (a.read b X.m.Q (a.pull (j.ordinary Δ (b.push (p₀.push y))))) = y
  rw [hf.lift,j.ordinary_base,b.identity,p₀.identity]

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
