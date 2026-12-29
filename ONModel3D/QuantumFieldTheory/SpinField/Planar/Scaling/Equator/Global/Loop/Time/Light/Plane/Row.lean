module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Norm

/-! # Row-dependent limits before the common mesh refinement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Ultra

theorem assemble {α : Type*} [TopologicalSpace α] {l : Filter ℕ} {a : α}
    {b : ℕ → α} (hb : Tendsto b l (𝓝 a)) {f : ℕ → Index → α}
    (h : ∀ i, Tendsto (f i) (mesh (pure i)) (𝓝 (b i))) :
    Tendsto (fun p : Index => f p.1 p) (mesh l) (𝓝 a) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨u,hu,ho,ha⟩ := mem_nhds_iff.mp hs
  apply eventually_mesh.mpr
  have ht : ∀ᶠ i in l, b i ∈ u := hb (ho.mem_nhds ha)
  filter_upwards [ht] with i hi
  have he : ∀ᶠ p in mesh (pure i), f i p ∈ s :=
    h i (mem_of_superset (ho.mem_nhds hi) hu)
  exact eventually_pure.mp (eventually_mesh.mp he)

variable {E : Index → Type*} [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace ℂ (E p)] {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem vector_of_row_error (hv : (V : Filter Index) ≤ mesh U) {x y : sections E}
    (h : ∀ i, Tendsto (fun p => ‖x.val p-y.val p‖) (mesh (pure i)) (𝓝 0)) :
    vector V x = vector V y := by
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  apply tendsto_nhds_unique (norm_vector V (x-y))
  exact (assemble (l := (U : Filter ℕ)) (b := fun _ => (0 : ℝ)) tendsto_const_nhds
    (f := fun _ p => ‖x.val p-y.val p‖) h).mono_left hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
