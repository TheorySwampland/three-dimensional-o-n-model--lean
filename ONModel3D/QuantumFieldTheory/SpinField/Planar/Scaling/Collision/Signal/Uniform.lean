module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Mark
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! At a fixed remote radius, every moving lattice choice has a limit
in its closed window. The two limits lie at distinct points of the open
slab. The continuum lower bound therefore holds uniformly over both
lattice windows with a fixed positive margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit eventual_uniform)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

theorem scale_pos (k : ℕ) : 0 < scale k :=
  mul_pos (Projection.coefficient_pos k) (Projection.remoteWeight_pos (k+2))

private theorem zone_compact (D : Ring.Zone) (hw : 0 < D.width) {i : Stage → Site}
    (hi : ∀ᶠ a in (cluster : Filter Stage), i a ∈ D.sites a.2) :
    ∃ x ∈ D.region, Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) := by
  have hm : D.region ∈ cluster.map (fun a => point a.2 (i a)) := by
    refine Ultrafilter.mem_map.mpr ?_
    filter_upwards [hi, (mesh_limit.mono_left cluster_le).eventually (D.in_region hw)]
      with a ha hb
    exact hb _ ha
  have hc : IsCompact D.region := isCompact_closedBall _ _
  obtain ⟨x,hx,ht⟩ := hc.ultrafilter_le_nhds' _ hm
  exact ⟨x,hx,ht⟩

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {k : ℕ}

theorem uniform (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2))
    {s : ℝ} (hs : s ≠ 0) {W : Peak.Windows} {B : ℝ}
    (hw : Peak.Strong W Δ (b (k+2)) B (k+2)) :
    ∀ᶠ p in limit, ∀ i ∈ W.first.sites p.2.2, ∀ j ∈ W.second.sites p.2.2,
      scale k/2 ≤ pair ν z Δ k s p.1 p.2 i j := by
  rw [limit, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (10:ℝ), hw.lower h hg hu hb hd (by omega)] with R hr hl
  refine eventual_uniform (S := fun a => W.first.sites a.2) fun i hi =>
    eventual_uniform (S := fun a => W.second.sites a.2) fun j hj => ?_
  obtain ⟨x,hx,hi'⟩ := zone_compact W.first W.pos hi
  obtain ⟨y,hy,hj'⟩ := zone_compact W.second W.pos hj
  have sx := W.slab (x := x) (Or.inl hx)
  have sy := W.slab (x := y) (Or.inr hy)
  have hne := W.ne hx hy
  refine (pair_limit h hg hu hb hr k s sx sy hne hi' hj').eventually_const_le ?_
  rw [marked_eq h hg hb hd hs hr sx sy hne]
  exact (half_lt_self (scale_pos k)).trans_le
    (le_mul_of_one_le_right (scale_pos k).le (hl x hx y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
