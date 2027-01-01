module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Series
import Mathlib.Tactic.Linarith

/-! The distant integration estimate on a hull follows from the same admissibility as in the hard-hole formula, uniformly for all sufficiently small holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Filter MeasureTheory
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Vector} {a b c d B R : ℝ}


open Set
variable {ι : Type} [Fintype ι] {z : ι → Vector} {f g : Vector → E} {d : ι → ℝ}

theorem separated_hull (h : ∀ i, radius (z i - x) < R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y, R ≤ radius (y-x) →
      ∀ i, ε * d i < radius (y-z i) := by
  have hg (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y, R ≤ radius (y-x) →
      ε * d i < radius (y-z i) := by
    have hh : Continuous (fun y => radius (y-x)) :=
      continuous_radius.comp (continuous_id.sub continuous_const)
    obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp
      (hh.continuousAt.preimage_mem_nhds (gt_mem_nhds (h i)))
    have hp : Tendsto (fun ε : ℝ => ε * d i) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq,zero_mul] using
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (d i)
    filter_upwards [hp.eventually (gt_mem_nhds hδ)] with ε hε y hy
    by_contra! he
    have hm : y ∈ Metric.ball (z i) δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (norm_le_radius _).trans_lt (he.trans_lt hε)
    exact (not_lt.mpr hy) (ht hm)
  exact (eventually_all.mpr hg).mono fun _ he y hy i => he i y hy

theorem outside_integrable (h : ∀ i, radius (z i - x) < R)
    (hf : Admissible z d f g) :
    IntegrableOn f {y | R ≤ radius (y-x)} := by
  have hs : Shrinks (fun t : ℝ => t) :=
    ⟨nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  obtain ⟨ε,⟨hi,_⟩,he⟩ := ((hf.split hs).and (separated_hull (d := d) h)).exists
  refine hi.integrableOn.congr_fun (fun y hy => ?_)
    (measurableSet_le measurable_const
      (continuous_radius.comp (continuous_id.sub continuous_const)).measurable)
  rw [hard,ite_eq_left (he _ hy)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
