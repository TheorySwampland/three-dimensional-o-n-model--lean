module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Topology.Sequences

/-! Extract a limiting direction on the unit sphere. Subsequence
testing then removes the direction hypothesis from the far-field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open QFTInfra.Foundation (Point radius)
open Stress.Geometry (radius_smul continuous_radius)
open Filter
open scoped Topology

theorem direction {x : ℕ → Point 2}
    (hd : Tendsto (fun n => radius (x n)) atTop atTop) :
    ∃ u : Point 2, radius u = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (radius (x (φ n)))⁻¹ • x (φ n)) atTop (𝓝 u) := by
  let w := fun n => (radius (x n))⁻¹ • x n
  have he (i) (hi : 0 < radius (x i)) : radius (w i) = 1 := by
    unfold w
    rw [radius_smul (inv_pos.mpr hi).le,inv_mul_cancel₀ hi.ne']
  have hb : ∀ᶠ n in atTop, w n ∈ Metric.closedBall (0 : Point 2) 1 := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Collision.norm_le_radius _).trans_eq (he n hn)
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_closedBall (0 : Point 2) 1).tendsto_subseq' hb.frequently
  refine ⟨u,?_,φ,hφ,hu⟩
  refine tendsto_nhds_unique ((continuous_radius.tendsto u).comp hu)
    (tendsto_const_nhds.congr' ?_)
  exact ((hd.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)).mono
    fun n hn => (he (φ n) hn).symm

theorem distant {f : Point 2 → ℝ} {a : ℝ}
    (h : ∀ x : ℕ → Point 2, Tendsto (fun n => radius (x n)) atTop atTop →
      ∀ u : Point 2, radius u = 1 →
        Tendsto (fun n => (radius (x n))⁻¹ • x n) atTop (𝓝 u) →
        Tendsto (f ∘ x) atTop (𝓝 a)) :
    Tendsto f (comap radius atTop) (𝓝 a) := by
  refine tendsto_iff_seq_tendsto.mpr fun x hx => ?_
  have hd := tendsto_comap_iff.mp hx
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨u,hn,φ,hφ,hu⟩ := direction (x := x ∘ ψ) (hd.comp hψ)
  exact ⟨φ,h (x ∘ ψ ∘ φ) ((hd.comp hψ).comp hφ.tendsto_atTop) u hn hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
