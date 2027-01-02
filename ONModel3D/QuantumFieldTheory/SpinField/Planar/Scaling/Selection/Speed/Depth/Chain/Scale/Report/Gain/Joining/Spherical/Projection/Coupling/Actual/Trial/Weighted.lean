module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Division

/-! Transport a weighted integral through the true change of chart and
sum before passing to the common cutoff limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {I : Type} [Fintype I]

open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Spherical.Atlas (openDomain change chart_change)
open Spherical.Mixed (scale)
open Module

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f : Atlas.Space → ℕ → Vector → J} {x : J}
    {z : Atlas.Space} {p : I → Atlas.Space}
    {w : I → Atlas.Space → ℝ} {s : I → Set Atlas.Space}

def weighted (w : I → Atlas.Space → ℝ) (p : I → Atlas.Space)
    (f : Atlas.Space → ℕ → Vector → J) (μ : Dual ℝ J) (j : ℕ) :=
  ∑ i, ∫ y, w i (Atlas.chart (p i) y) * μ (f (p i) j y)

def divided (s : I → Set Atlas.Space) (p : I → Atlas.Space)
    (f : Atlas.Space → ℕ → Vector → J) (μ : Dual ℝ J) (j : ℕ) :=
  ∑ i, ∫ y in Atlas.chart (p i) ⁻¹' s i, μ (f (p i) j y)

theorem weighted_limit (hw : Sharing w) (hz : ‖z‖ = 1)
    (hp : ∀ i, ‖p i‖ = 1) (hf : Approach Set.univ (f z) x)
    (h : ∀ i j, ∀ y ∈ openDomain z (p i),
      (scale z (p i) y).val^3 • f (p i) j (change z (p i) y) = f z j y)
    (μ : Dual ℝ J) :
    (∀ᶠ j in atTop, ∀ i, Integrable (fun y => w i (Atlas.chart (p i) y) * μ (f (p i) j y))) ∧
      Tendsto (weighted w p f μ) atTop (𝓝 (μ x)) := by
  have hh (i : I) (j : ℕ) : Stitch.Across Set.univ z (p i)
      (fun y => w i (Atlas.chart z y) * μ (f z j y)) (fun y => w i (Atlas.chart (p i) y) * μ (f (p i) j y)) := by
    refine Stitch.across hz (hp i) MeasurableSet.univ fun y hy => ?_
    have he := congrArg μ (h i j y hy)
    rw [map_smul,smul_eq_mul] at he
    rw [smul_eq_mul,chart_change hz (hp i) hy,mul_left_comm,he]
  simp only [Stitch.Across,Set.preimage_univ,integrableOn_univ,setIntegral_univ] at hh
  obtain ⟨hi,ht⟩ := hf μ
  simp only [integrableOn_univ,setIntegral_univ] at hi ht
  refine ⟨hi.mono fun j hj i => (hh i j).1.mpr (hw.integrable i z hj),ht.congr' ?_⟩
  filter_upwards [hi] with j hj
  exact (hw.integral z hj).symm.trans (Finset.sum_congr rfl fun i _ => (hh i j).2.symm)

theorem divided_limit (hs : Division s) (hz : ‖z‖ = 1)
    (hp : ∀ i, ‖p i‖ = 1) (hf : Approach Set.univ (f z) x)
    (h : ∀ i j, ∀ y ∈ openDomain z (p i),
      (scale z (p i) y).val^3 • f (p i) j (change z (p i) y) = f z j y)
    (μ : Dual ℝ J) :
    (∀ᶠ j in atTop, ∀ i, IntegrableOn (fun y => μ (f (p i) j y)) (Atlas.chart (p i) ⁻¹' s i)) ∧
      Tendsto (divided s p f μ) atTop (𝓝 (μ x)) := by
  obtain ⟨hi,ht⟩ := weighted_limit hs.sharing hz hp hf h μ
  refine ⟨?_,ht.congr' (Filter.Eventually.of_forall fun j => ?_)⟩
  · filter_upwards [hi] with j hj i
    apply (integrable_indicator_iff ((chart_continuous (p i)).measurable (hs.measurable i))).mp
    refine (hj i).congr (.of_forall fun y => ?_)
    by_cases hy : Atlas.chart (p i) y ∈ s i <;> simp [assignment,hy,Set.mem_preimage]
  exact Finset.sum_congr rfl fun i _ => hs.integral i (p i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
