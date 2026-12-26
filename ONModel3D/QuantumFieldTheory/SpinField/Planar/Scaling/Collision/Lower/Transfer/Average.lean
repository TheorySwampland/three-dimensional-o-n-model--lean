module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Uniform estimates for one and two independently sampled sites. The
radii are held fixed throughout each lattice limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage cluster)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (avg)
open scoped Topology

variable {Δ s r M : ℝ}

/-- A bound along every moving choice in a shell controls the entire
normalized cube average on one event of the splitting ultrafilter. -/
theorem avg_le {F : Stage → Site → ℝ} (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
        ∀ᶠ a in (cluster : Filter Stage), |F a (i a)| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage),
      |avg a.2 (zone Δ r).center (zone Δ r).width (F a)| ≤ M := by
  have hu : ∀ᶠ a in (cluster : Filter Stage), ∀ i ∈ (zone Δ r).sites a.2, |F a i| ≤ M := by
    refine Cloud.eventual_uniform (S := fun a => (zone Δ r).sites a.2)
      (H := fun a i => |F a i| ≤ M) ?_
    intro i hi
    obtain ⟨x,hx,ht⟩ := zone_compact hr hi
    exact he x hx i ht
  exact hu.mono fun _ ha => Ring.abs_avg_le_of_forall ha

/-- Both sites can depend on the same stage. In particular the same
argument applies when the two radii agree. -/
theorem double_avg_le {F : Stage → Site → Site → ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y) →
        ∀ᶠ a in (cluster : Filter Stage), |F a (i a) (j a)| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage),
      |avg a.2 (zone Δ s).center (zone Δ s).width (fun i =>
        avg a.2 (zone Δ r).center (zone Δ r).width (F a i))| ≤ M := by
  refine avg_le (Δ := Δ) (F := fun a i => avg a.2 (zone Δ r).center (zone Δ r).width (F a i))
    hs fun x hx i hi => ?_
  exact avg_le (Δ := Δ) (F := fun a => F a (i a)) hr fun y hy j hj => he x hx y hy i j hi hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
