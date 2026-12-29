module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Limit
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Extend translation convergence from bounded cylinders to all square-integrable readings by isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level

open Critical Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Scaling.Selection.Letter.Packet.Field
open Strong.Exterior (Cylinder)
open Annulus (move)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (Space pull)
open scoped Topology

variable {μ : FieldLaw 2} {x : ℕ → Point 2}

private theorem distance {X Y : Space μ.toMeasure} {f g : Field 2 → ℝ}
    (hf : ⇑X =ᵐ[μ.toMeasure] f) (hg : ⇑Y =ᵐ[μ.toMeasure] g) :
    dist X Y ^ 2 = ∫ ω, (f ω - g ω)^2 ∂μ.toMeasure := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub X Y,hf,hg] with ω he hx hy
  simp only [he,Pi.sub_apply,hx,hy,Real.inner_apply,sq]

theorem strong (hm : ∀ u, MeasurePreserving (move u) μ.toMeasure μ.toMeasure)
    (hx : Tendsto x atTop (𝓝 0)) (X : Space μ.toMeasure) :
    Tendsto (fun i => pull (hm (x i)) X) atTop (𝓝 X) := by
  let L (i : ℕ) := pull (hm (x i))
  let B := {Z : Space μ.toMeasure | Tendsto (fun i => L i Z) atTop (𝓝 Z)}
  have he : Equicontinuous (fun i => ⇑(L i)) :=
    fun _ => Metric.equicontinuousAt_iff.mpr fun ε hε =>
      ⟨ε,hε,fun y hy i => by rw [(L i).isometry.dist_eq,dist_comm]; exact hy⟩
  have hc : IsClosed B :=
    he.isClosed_setOfPred_tendsto (l := atTop) (f := id) continuous_id
  apply hc.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hy⟩ := Strong.Exterior.dense μ (Block.Joint.full_read
    (Lp.stronglyMeasurable X).measurable) (Lp.memLp X) (pow_pos hε 2)
  let Z := (hY.memLp μ.toMeasure).toLp Y
  have hz : ⇑Z =ᵐ[μ.toMeasure] Y := (hY.memLp μ.toMeasure).coeFn_toLp
  refine ⟨Z,?_,?_⟩
  · change Tendsto (fun i => L i Z) atTop (𝓝 Z)
    have ht : Tendsto (fun i => dist (L i Z) Z ^ 2) atTop (𝓝 0) := by
      refine (cylinder_motion μ hY hx).congr fun i => ?_
      have hm' := hm (x i)
      have hw : ⇑(L i Z) =ᵐ[μ.toMeasure] Y ∘ move (x i) :=
        (Lp.coeFn_compMeasurePreserving Z hm').trans
          (hm'.quasiMeasurePreserving.ae_eq_comp hz)
      exact (distance hw hz).symm
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using ht.sqrt
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rwa [distance (EventuallyEq.rfl : ⇑X =ᵐ[μ.toMeasure] ⇑X) hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level
end
