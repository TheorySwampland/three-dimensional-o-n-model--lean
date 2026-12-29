module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Geometry

/-! # Comparing finite periodic energies with energies incident to an update -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area place_inj)
open scoped InnerProductSpace

variable {b d : ℕ+}

/-- The horizontal energy in the two positive coordinate directions. -/
def horizontal (u : Flat.Section b d → Spin 2) : ℝ :=
  ∑ j : Fin 2, ∑ i : Flat.Section b d, ⟪(u i).val, (u (i + sectionStep b d j)).val⟫_ℝ

/-- The vertical energy between two consecutive sections. -/
def verticalEnergy (u v : Flat.Section b d → Spin 2) : ℝ :=
  ∑ i : Flat.Section b d, ⟪(u i).val, (v i).val⟫_ℝ

private theorem sum_section_edges (a : Flat.Section b d) {A : Finset Sweep.Site}
    (h : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood A))) (j : Fin 2) (f : Flat.Section b d → ℝ)
    (hf : ∀ i, i ∉ A.image (sectionAt a) → i + sectionStep b d j ∉ A.image (sectionAt a) → f i = 0) :
    (∑ z ∈ edgeStarts A j, f (sectionAt a z)) = ∑ i, f i := by
  classical
  rw [← Finset.sum_image (fun _ hx _ hy => h (edgeStart_mem_neighbourhood hx)
      (edgeStart_mem_neighbourhood hy))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf
  · intro hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    exact hi (Finset.mem_image_of_mem _ (mem_edgeStarts.mpr (.inl hz)))
  · intro hA
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hA
    have he' : sectionAt a (z - edgeStep j) = i := by
      apply add_right_cancel (b := sectionStep b d j)
      rwa [← sectionAt_step, sub_add_cancel]
    exact hi (Finset.mem_image.mpr ⟨z - edgeStep j,
      mem_edgeStarts.mpr (.inr (by rwa [sub_add_cancel])), he'⟩)

theorem horizontal_change (a : Flat.Section b d) {s : Finset Bit}
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    {σ τ : SpinConfiguration 2} {u w : Flat.Section b d → Spin 2}
    (hσ : ∀ z, σ (place z) = u (sectionAt a z))
    (hτ : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), τ (place z) = w (sectionAt a z))
    (hoff : ∀ i ∉ (s.image Prod.fst).image (sectionAt a), w i = u i) :
    energy 2 (CenterPlane.flatBonds 0 (area s)) τ -
      energy 2 (CenterPlane.flatBonds 0 (area s)) σ = horizontal w - horizontal u := by
  rw [energy_apply, energy_apply, ← Finset.sum_sub_distrib, sum_flatBonds, horizontal,
    horizontal, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib]
  let f (i : Flat.Section b d) :=
    ⟪(w i).val, (w (i + sectionStep b d j)).val⟫_ℝ -
      ⟪(u i).val, (u (i + sectionStep b d j)).val⟫_ℝ
  have hf : ∀ i, i ∉ (s.image Prod.fst).image (sectionAt a) →
      i + sectionStep b d j ∉ (s.image Prod.fst).image (sectionAt a) → f i = 0 := by
    intro i h₁ h₂
    simp [f, hoff i h₁, hoff _ h₂]
  change _ = ∑ i, f i
  rw [← sum_section_edges a hq j f hf]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [bondValue_apply, target, ← place_step, hσ, hτ z (edgeStart_mem_neighbourhood hz),
    hτ (z + edgeStep j) (edgeEnd_mem_neighbourhood hz), sectionAt_step, f]

theorem vertical_change (a : Flat.Section b d) {s : Finset Bit}
    (hq : Set.InjOn (sectionAt a) (↑(s.image Prod.fst)))
    {σ τ : SpinConfiguration 2} {u w v : Flat.Section b d → Spin 2}
    (hσ : ∀ z, σ (place z) = u (sectionAt a z))
    (hτ : ∀ z ∈ s.image Prod.fst, τ (place z) = w (sectionAt a z))
    (hv : ∀ z, σ (place z + Pi.single 0 1) = v (sectionAt a z))
    (hoff : ∀ i ∉ (s.image Prod.fst).image (sectionAt a), w i = u i) :
    (∑ z ∈ area s, ⟪(τ z).val - (σ z).val, (σ (z + Pi.single 0 1)).val⟫_ℝ) =
      verticalEnergy w v - verticalEnergy u v := by
  classical
  let f (i : Flat.Section b d) := ⟪(w i).val - (u i).val, (v i).val⟫_ℝ
  have hf : (∑ i ∈ (s.image Prod.fst).image (sectionAt a), f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [f, hoff i hi]
  rw [verticalEnergy, verticalEnergy, ← Finset.sum_sub_distrib]
  simp only [← inner_sub_left]
  change _ = ∑ i, f i
  rw [← hf, Finset.sum_image (fun _ hx _ hy => hq hx hy),
    area_eq_image, Finset.sum_image (g := place) (fun _ _ _ _ he => place_inj he)]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [f, hσ, hτ z hz, hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
