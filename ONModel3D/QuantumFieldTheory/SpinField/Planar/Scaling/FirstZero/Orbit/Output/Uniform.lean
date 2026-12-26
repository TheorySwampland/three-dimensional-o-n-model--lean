module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! At every sufficiently large returning radius, the two moving
lattice sites have distinct limits in the closed probe windows.
The positive margin is uniform over both windows on the same tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage mesh_limit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

private theorem zone_compact (U : Tail) (D : Ring.Zone) (hw : 0 < D.width) {i : Stage → Site}
    (hi : ∀ᶠ a in (stage U : Filter Stage), i a ∈ D.sites a.2) :
    ∃ x ∈ D.region, Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) := by
  have hm : D.region ∈ (stage U).map (fun a => point a.2 (i a)) := by
    refine Ultrafilter.mem_map.mpr ?_
    filter_upwards [hi, (mesh_limit.mono_left (cluster_le U)).eventually (D.in_region hw)]
      with a ha hb
    exact hb _ ha
  have hc : IsCompact D.region := isCompact_closedBall _ _
  obtain ⟨x,hx,ht⟩ := hc.ultrafilter_le_nhds' _ hm
  exact ⟨x,hx,ht⟩

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} {k : ℕ}

theorem uniform_at {Γ : Ring.Gauge} (h : SelectedAt ν S z μ Γ q) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0) {W : Peak.Windows} {B : ℝ}
    (hw : Peak.StrongAt W Γ (unitReading μ (k+2)) B (k+2)) :
    ∀ᶠ p in limit q, ∀ i ∈ W.first.sites p.2.2, ∀ j ∈ W.second.sites p.2.2,
      Signal.scale k/2 ≤ Signal.pairAt ν z Γ k s p.1 p.2 i j := by
  rw [limit, eventually_curry_iff]
  filter_upwards [(eventually_ge_atTop (10:ℝ)).filter_mono q.far_le,
    TopPair.lower_at hw h hd (by omega)] with R hr hl
  refine eventual_uniform q.main (S := fun a => W.first.sites a.2) fun i hi =>
    eventual_uniform q.main (S := fun a => W.second.sites a.2) fun j hj => ?_
  obtain ⟨x,hx,hi'⟩ := zone_compact q.main W.first W.pos hi
  obtain ⟨y,hy,hj'⟩ := zone_compact q.main W.second W.pos hj
  have sx := W.slab (x := x) (Or.inl hx)
  have sy := W.slab (x := y) (Or.inr hy)
  have hne := W.ne hx hy
  refine (pair_limit_at h.toSampleAt hr k s sx sy hne hi' hj').eventually_const_le ?_
  rw [marked_eq_at h.toSampleAt hd hs hr sx sy hne]
  exact (half_lt_self (Signal.scale_pos k)).trans_le
    (le_mul_of_one_le_right (Signal.scale_pos k).le (hl x hx y hy))

theorem uniform (h : Selected ν S z μ Δ q) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0) {W : Peak.Windows} {B : ℝ}
    (hw : Peak.Strong W Δ (unitReading μ (k+2)) B (k+2)) :
    ∀ᶠ p in limit q, ∀ i ∈ W.first.sites p.2.2, ∀ j ∈ W.second.sites p.2.2,
      Signal.scale k/2 ≤ Signal.pair ν z Δ k s p.1 p.2 i j := by
  simpa only [Signal.pair_power] using uniform_at h.general hd hs hw.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
