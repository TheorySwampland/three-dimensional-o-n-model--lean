module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! At each fixed radius compactness selects a physical center on the
chosen stage ultrafilter. Estimates for every moving site thus hold
uniformly for one or two independently sampled cubes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Return (Tail)
open Cloud (Stage mesh_limit)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Lower (zone zoneAt)
open Collision.Ring (avg)
open scoped Topology

variable (U : Tail) {Γ : Ring.Gauge} {Δ s r M : ℝ}

theorem zone_compact {i : Stage → Site} (hr : 0 < r)
    (hi : ∀ᶠ a in (stage U : Filter Stage), i a ∈ (zone Δ r).sites a.2) :
    ∃ x ∈ (zone Δ r).region,
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) := by
  have hw : 0 < (zone Δ r).width := div_pos hr (by norm_num)
  have hm : (zone Δ r).region ∈ (stage U).map (fun a => point a.2 (i a)) := by
    refine Ultrafilter.mem_map.mpr ?_
    filter_upwards [hi, (mesh_limit.mono_left (cluster_le U)).eventually ((zone Δ r).in_region hw)]
      with a ha hb
    exact hb _ ha
  have hc : IsCompact (zone Δ r).region := isCompact_closedBall _ _
  obtain ⟨x, hx, ht⟩ := hc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x, hx, ht⟩

/-- A bound along every moving choice in a shell controls the entire
normalized cube average on one event of the splitting ultrafilter. -/
theorem avg_le {F : Stage → Site → ℝ} (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
        ∀ᶠ a in (stage U : Filter Stage), |F a (i a)| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage),
      |avg a.2 (zone Δ r).center (zone Δ r).width (F a)| ≤ M := by
  have hu : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ (zone Δ r).sites a.2, |F a i| ≤ M := by
    refine eventual_uniform U (S := fun a => (zone Δ r).sites a.2)
      (H := fun a i => |F a i| ≤ M) ?_
    intro i hi
    obtain ⟨x,hx,ht⟩ := zone_compact U hr hi
    exact he x hx i ht
  exact hu.mono fun _ ha => Ring.abs_avg_le_of_forall ha

/-- Both sites can depend on the same stage. In particular the same
argument applies when the two radii agree. -/
theorem double_avg_le {F : Stage → Site → Site → ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
        ∀ᶠ a in (stage U : Filter Stage), |F a (i a) (j a)| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage),
      |avg a.2 (zone Δ s).center (zone Δ s).width (fun i =>
        avg a.2 (zone Δ r).center (zone Δ r).width (F a i))| ≤ M := by
  refine avg_le U (Δ := Δ) (F := fun a i => avg a.2 (zone Δ r).center (zone Δ r).width (F a i))
    hs fun x hx i hi => ?_
  exact avg_le U (Δ := Δ) (F := fun a => F a (i a)) hr fun y hy j hj => he x hx y hy i j hi hj

theorem zone_compact_at {i : Stage → Site} (hr : 0 < r)
    (hi : ∀ᶠ a in (stage U : Filter Stage), i a ∈ (zoneAt Γ r).sites a.2) :
    ∃ x ∈ (zoneAt Γ r).region,
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) :=
  zone_compact U (Δ := 0) (i := i) hr hi

theorem avg_le_at {F : Stage → Site → ℝ} (hr : 0 < r)
    (he : ∀ x ∈ (zoneAt Γ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
        ∀ᶠ a in (stage U : Filter Stage), |F a (i a)| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage),
      |avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width (F a)| ≤ M :=
  avg_le U (Δ := 0) (F := F) hr he

theorem double_avg_le_at {F : Stage → Site → Site → ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : ∀ x ∈ (zoneAt Γ s).region, ∀ y ∈ (zoneAt Γ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
        ∀ᶠ a in (stage U : Filter Stage), |F a (i a) (j a)| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage),
      |avg a.2 (zoneAt Γ s).center (zoneAt Γ s).width (fun i =>
        avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width (F a i))| ≤ M :=
  double_avg_le U (Δ := 0) (F := F) hs hr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
