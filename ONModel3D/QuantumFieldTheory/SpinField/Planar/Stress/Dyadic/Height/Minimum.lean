module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Count

/-! # One private dose per segment of the reporting grid

For a fixed geometry, collect all private heights used by the central
cells of each segment. An estimate averaged over one common dose per
segment then bounds the expectation under the original stationary law.
The cost is uniform in the private offset and in the number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open QFTInfra.Foundation

def centers (k : ℕ) (D : ℝ) (w : Point 2) (V : Finset Site) : Finset (Point 2) :=
  V.image (fun i => point k D i - w)

def selected (k : ℕ) (D : ℝ) (w : Point 2) (V : Finset Site) : Finset Site :=
  indices (centers k D w V)

theorem selected_plateau (k : ℕ) (D : ℝ) (w : Point 2)
    {V : Finset Site} {i : Site} (hi : i ∈ V) :
    1 ≤ slope (selected k D w V) (point k D i - w) :=
  slope_indices (Finset.mem_image_of_mem _ hi)

theorem selected_far (k : ℕ) (D : ℝ) (w : Point 2)
    {V : Finset Site} {i : Site} (h : ∀ j ∈ V, 8 ≤ ‖point k D i - point k D j‖) :
    slope (selected k D w V) (point k D i - w) = 0 := by
  apply slope_far
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  rw [sub_sub_sub_cancel_right]
  exact h j hj

theorem selected_disjoint (k : ℕ) (D : ℝ) (w : Point 2)
    {V W : Finset Site} (h : ∀ i ∈ V, ∀ j ∈ W, 8 ≤ ‖point k D i - point k D j‖) :
    Disjoint (selected k D w V) (selected k D w W) := by
  apply disjoint_indices
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  rw [sub_sub_sub_cancel_right]
  exact h i hi j hj

theorem fixed_offset (k : ℕ) (D : ℝ) (w : Point 2) {R : ℕ}
    {L : List (Finset Site)} (hL : ∀ V ∈ L, V.Nonempty)
    (hR : ∀ V ∈ L, ∃ z, ∀ i ∈ V, ‖point k D i-z‖ ≤ (R : ℝ))
    {F : (Site → ℝ) → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞}
    (hb : DoseBound B (L.map (selected k D w))
      (fun a => F (fun i => observe a (point k D i - w)))) :
    (∫⁻ b, F (level k D (w,b)) ∂uniform) ≤ price R ^ L.length * B := by
  rw [← List.length_map (f := centers k D w)]
  have he : L.map (selected k D w) = (L.map (centers k D w)).map indices := by
    rw [List.map_map]
    rfl
  rw [he] at hb
  refine estimate_bounded (fun i => point k D i - w) ?_ ?_ hf hb
  · intro V hV
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hV
    exact (hL U hU).image _
  · intro V hV
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hV
    obtain ⟨z,hz⟩ := hR U hU
    refine ⟨z-w, fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [sub_sub_sub_cancel_right]
    exact hz i hi

/-- The test can read the phase and the full grid of heights. Outside
randomness, such as the other grid, may be fixed throughout the argument. -/
theorem level_estimate (k : ℕ) (D : ℝ) {R : ℕ}
    {L : List (Finset Site)} (hL : ∀ V ∈ L, V.Nonempty)
    (hR : ∀ V ∈ L, ∃ z, ∀ i ∈ V, ‖point k D i-z‖ ≤ (R : ℝ))
    {F : Point 2 → (Site → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    {B : ℝ≥0∞}
    (hb : ∀ w ∈ Root.cell, DoseBound B (L.map (selected k D w))
      (fun a => F w (fun i => observe a (point k D i - w)))) :
    (∫⁻ ω, F ω.1 (level k D ω) ∂law.toMeasure) ≤ price R ^ L.length * B := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have hm : Measurable fun ω : Label => F ω.1 (level k D ω) :=
    hf.comp (measurable_fst.prodMk (Measurable.of_eval (measurable_level k D)))
  change (∫⁻ ω, F ω.1 (level k D ω) ∂Root.offsetLaw.toMeasure.prod uniform) ≤ _
  rw [lintegral_prod _ hm.aemeasurable]
  have ha : ∀ᵐ w ∂Root.offsetLaw.toMeasure, w ∈ Root.cell :=
    ae_restrict_mem Root.measurableSet_cell
  refine (lintegral_mono_ae (g := fun _ => price R ^ L.length * B) ?_).trans_eq (by simp)
  exact ha.mono fun w hw =>
    fixed_offset k D w hL hR (hf.comp (measurable_const.prodMk measurable_id)) (hb w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
