module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Motion.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Single

/-! The single unpaired score requires the one-coordinate posterior
comparison. The same marked-word price applies to both the first
derivative and the higher cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Root (Trim)
open Response.Probe (normal unitOne square_sub score_gap)

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {ν : Grid.Law} {h a B M : ℝ} {u : J ↪ I} {n : ℕ}

theorem trimmed_one (ht : Bounds ν h a B T) (hu : Trim T U u M)
    (ha : 0 < a) (hB : 1 ≤ B) (e : Fin n ↪ I × Fin 2) (c : ℝ)
    (i : J) (d : Axis) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (unitOne ν T h (u i) d p - unitOne ν U h i d (Trim.restrict u p)) *
        mark T e c p) (trimCost ν T U u h a B c n (fun _ : Fin 1 => i) (fun _ => d)) := by
  have hh := ht.trim hu
  have hp := Trim.preserving_restrict ν u
  have hs := square_sub (ht.single_square ha hB (u i) d)
    ((hh.single_square ha hB i d).comap hp)
  refine weighted ht ha hB e c hs ?_
  let j : Fin 1 → I := fun _ => u i
  let k : Fin 1 → J := fun _ => i
  let b : Fin 1 → Axis := fun _ => d
  have h₁ := fun t => (ht.signal t).measurable
  have h₂ := fun t => (hh.signal t).measurable
  have hg := Cluster.gap_test ν ν h₁ (fun r l g => (ht.velocity r l g).measurable)
    h₂ (fun r l g => (hh.velocity r l g).measurable) (measurable_output h₁)
    ((measurable_output h₂).comp hp.measurable) j k b b
  have hx := (Cluster.scale_square ha hB ht.signal).max_pair
    ((Cluster.scale_square ha hB hh.signal).comap hp)
  refine Cluster.average ha hB (D := Grid.dimension I + Grid.dimension J)
    (hx.mono ?_) hg.1 (hg.integrable _) (fun _ => tvDist_nonneg) ?_
  · have hi := Grid.dimension_pos I
    have hj := Grid.dimension_pos J
    have hc := Cluster.scaleCost_pos ha hB
    rw [two_mul, add_mul]
    gcongr
    · exact le_add_of_nonneg_right hj.le
    · exact le_add_of_nonneg_left hi.le
  filter_upwards with p
  let y := output T.signal p
  let z := output U.signal (Trim.restrict u p)
  have he : ∀ t v, y (j t, v) = z (k t, v) := fun _ v => hu.report p.1 p.2 i v
  have hgap {R : ℝ} := score_gap (R := R) (y := y) (z := z) (i := j) (j := k) ha hB ht hh
  rcases le_total (Posterior.size y) (Posterior.size z) with hy | hz
  · rw [max_eq_right (pow_le_pow_left₀ (Posterior.size_pos y).le hy 3)]
    exact hgap hy le_rfl b he
  · rw [max_eq_left (pow_le_pow_left₀ (Posterior.size_pos z).le hz 3)]
    exact hgap le_rfl hz b he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
