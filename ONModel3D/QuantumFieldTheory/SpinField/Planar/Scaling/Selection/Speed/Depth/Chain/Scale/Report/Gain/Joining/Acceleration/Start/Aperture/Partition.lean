module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach

/-! Integrate every piece in its own chart, then take the joint cutoff limit. No individual limit at a cell boundary is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {n : ℕ}

open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Spherical.Atlas (openDomain change)
open Spherical.Mixed (scale)
open Module

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f : Atlas.Space → ℕ → Vector → J} {x : J}
    {z : Atlas.Space} {p : Fin (Atlas.count n) → Atlas.Space}

def pieced (p : Fin (Atlas.count n) → Atlas.Space)
    (f : Atlas.Space → ℕ → Vector → J) (μ : Dual ℝ J) (j : ℕ) :=
  ∑ i, ∫ y in chart (p i) ⁻¹' piece i, μ (f (p i) j y)

theorem partition (hn : 0 < n) (hz : ‖z‖ = 1)
    (hp : ∀ i, ‖p i‖ = 1) (hf : Approach Set.univ (f z) x)
    (h : ∀ i j, ∀ y ∈ openDomain z (p i),
      (scale z (p i) y).val^3 • f (p i) j (change z (p i) y) = f z j y)
    (μ : Dual ℝ J) :
    (∀ᶠ j in atTop, ∀ i, IntegrableOn (fun y => μ (f (p i) j y)) (chart (p i) ⁻¹' piece i)) ∧
      Tendsto (pieced p f μ) atTop (𝓝 (μ x)) := by
  have hh (i : Fin (Atlas.count n)) (j : ℕ) :
      Stitch.Across (piece i) z (p i) (fun y => μ (f z j y)) (fun y => μ (f (p i) j y)) := by
    refine Stitch.across hz (hp i) (piece_measurable i) fun y hy => ?_
    rw [← map_smul,h i j y hy]
  obtain ⟨hi,ht⟩ := hf μ
  simp only [integrableOn_univ,setIntegral_univ] at hi ht
  refine ⟨hi.mono fun j hj i => (hh i j).1.mpr hj.integrableOn,ht.congr' ?_⟩
  filter_upwards [hi] with j hj
  exact (piece_sum hn z hj).symm.trans (Finset.sum_congr rfl fun i _ => (hh i j).2.symm)

theorem recover {v : Fin (Atlas.count n) → J}
    (h : ∀ μ : Dual ℝ J, Tendsto (pieced p f μ) atTop (𝓝 (μ x)))
    (hv : ∀ i, Approach (chart (p i) ⁻¹' piece i) (f (p i)) (v i)) :
    x = ∑ i, v i := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro μ
  rw [map_sub,map_sum,tendsto_nhds_unique (h μ) (tendsto_finsetSum _ fun i _ => (hv i μ).2),
    sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
