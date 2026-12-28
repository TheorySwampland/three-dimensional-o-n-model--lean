module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity.Surface

/-! Joint continuity in the radius and the magnetic law means
continuity of the norm and of all bounded magnetic pairings. On
each fixed law this gives ordinary Hilbert space continuity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
include h hν hf

theorem AnnularSource.continuousOn_norm :
    ContinuousOn (fun x : Spacing × FieldLaw 2 => ‖insertionAt ν hS f x.1 x.2‖)
      (Set.univ ×ˢ clusterLaws ν S f) := by
  refine Equator.Orbit.continuousOn_of_moving hν hS hf
    (F := fun r Q => ‖insertionAt ν hS f r Q‖) (fun r a => ‖sampleAt ν r a‖) ?_
  intro a t r Q ha hl ht
  exact (h.sample_limit hν hf ha hl ht).norm (rounded_limit hν hS hf ha hl).1

theorem AnnularSource.continuousOn_pair (F : Test) :
    ContinuousOn (fun x : Spacing × FieldLaw 2 =>
      ⟪insertionAt ν hS f x.1 x.2,probe x.2 F⟫_ℝ) (Set.univ ×ˢ clusterLaws ν S f) := by
  refine Equator.Orbit.continuousOn_of_moving hν hS hf
    (F := fun r Q => ⟪insertionAt ν hS f r Q,probe Q F⟫_ℝ)
    (fun r a => ⟪sampleAt ν r a,
      read ν hS f (reciprocal (meshRadius a) (meshRadius_pos _)) F⟫_ℝ) ?_
  intro a t r Q ha hl ht
  exact (h.sample_limit hν hf ha hl ht).inner (rounded_limit hν hS hf ha hl).1
    (strong_read hS f _ ν Q F)

theorem AnnularSource.dist_sq (hQ : Q ∈ clusterLaws ν S f) (r s : Spacing) :
    dist (insertionAt ν hS f r Q) (insertionAt ν hS f s Q) ^ 2 =
      |‖insertionAt ν hS f r Q‖ ^ 2 - ‖insertionAt ν hS f s Q‖ ^ 2| := by
  have he {r s : Spacing} (hrs : r ≤ s) :
      dist (insertionAt ν hS f r Q) (insertionAt ν hS f s Q) ^ 2 =
        ‖insertionAt ν hS f r Q‖ ^ 2 - ‖insertionAt ν hS f s Q‖ ^ 2 := by
    rw [dist_eq_norm,norm_sub_sq_real,h.inner_insertionAt hν hf hQ _ _ hrs]
    ring
  rcases le_total r s with hr|hs
  · rw [← he hr,abs_of_nonneg (sq_nonneg _)]
  rw [dist_comm,abs_sub_comm,← he hs,abs_of_nonneg (sq_nonneg _)]

theorem AnnularSource.continuous_insertionAt (hQ : Q ∈ clusterLaws ν S f) :
    Continuous (fun r : Spacing => insertionAt ν hS f r Q) := by
  have hc : Continuous (fun r : Spacing => (r,Q)) := continuous_id.prodMk continuous_const
  have hn : Continuous (fun r : Spacing => ‖insertionAt ν hS f r Q‖) :=
    (h.continuousOn_norm hν hf).comp_continuous hc (fun _ => ⟨Set.mem_univ _,hQ⟩)
  refine continuous_iff_continuousAt.mpr fun r => tendsto_iff_dist_tendsto_zero.mpr ?_
  have ht := (((hn.tendsto r).pow 2).sub_const (‖insertionAt ν hS f r Q‖ ^ 2)).abs.sqrt
  simpa only [sub_self,abs_zero,Real.sqrt_zero,← h.dist_sq hν hf hQ,
    Real.sqrt_sq dist_nonneg] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
