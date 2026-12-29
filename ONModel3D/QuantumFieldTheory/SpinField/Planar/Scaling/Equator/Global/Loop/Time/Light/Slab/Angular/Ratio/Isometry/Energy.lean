module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Isometry.Address
import Mathlib.Tactic.Abel

/-! # A finite horizontal update in any signed orientation -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area place_inj)
open scoped InnerProductSpace

variable {b d : ℕ+}

private theorem sum_periodic_support (q : Sweep.Site → Flat.Section b d) {A : Finset Sweep.Site}
    (h : Set.InjOn q (↑A)) (f : Flat.Section b d → ℝ)
    (hf : ∀ i ∉ A.image q, f i = 0) :
    (∑ z ∈ A, f (q z)) = ∑ i, f i := by
  rw [← Finset.sum_image (fun _ hx _ hy => h hx hy)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i hi

private theorem horizontal_oriented (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool)
    (u : Flat.Section b d → Spin 2) :
    (∑ j : Fin 2, ∑ i : Flat.Section b d, ⟪(u i).val, (u (i + orientedStep b d e σ j)).val⟫_ℝ) =
      horizontal u := by
  unfold horizontal
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  by_cases h : σ (e.symm j)
  · simp only [orientedStep, ite_eq_left h]
    let z := sectionStep b d (e.symm j)
    let f (i : Flat.Section b d) := ⟪(u i).val, (u (i + -z)).val⟫_ℝ
    change ∑ i, f i = ∑ i, ⟪(u i).val, (u (i + z)).val⟫_ℝ
    rw [← Equiv.sum_comp (Equiv.addLeft z) f]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : z + i + -z = i := by abel
    change ⟪(u (z + i)).val, (u (z + i + -z)).val⟫_ℝ = _
    rw [hi, add_comm z i, real_inner_comm]
  · simp only [orientedStep, ite_eq_right h]

theorem horizontal_change_oriented (q : Sweep.Site → Flat.Section b d)
    (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool)
    (hqstep : ∀ z j, q (z + edgeStep j) = q z + orientedStep b d e σ j)
    {s : Finset Bit} (hq : Set.InjOn q (↑(edgeNeighbourhood (s.image Prod.fst))))
    {ξ η : SpinConfiguration 2} {u w : Flat.Section b d → Spin 2}
    (hξ : ∀ z, ξ (place z) = u (q z))
    (hη : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), η (place z) = w (q z))
    (hoff : ∀ i ∉ (s.image Prod.fst).image q, w i = u i) :
    energy 2 (CenterPlane.flatBonds 0 (area s)) η -
      energy 2 (CenterPlane.flatBonds 0 (area s)) ξ = horizontal w - horizontal u := by
  rw [energy_apply, energy_apply, ← Finset.sum_sub_distrib, sum_flatBonds,
    ← horizontal_oriented e σ w, ← horizontal_oriented e σ u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  let A := s.image Prod.fst
  let k := orientedStep b d e σ j
  let f (i : Flat.Section b d) :=
    ⟪(w i).val, (w (i + k)).val⟫_ℝ - ⟪(u i).val, (u (i + k)).val⟫_ℝ
  have hs : Set.InjOn q (↑(edgeStarts A j)) := hq.mono (fun _ h => edgeStart_mem_neighbourhood h)
  have hf : ∀ i ∉ (edgeStarts A j).image q, f i = 0 := by
    intro i hi
    have hi₀ : i ∉ A.image q := by
      rintro hi₀
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi₀
      exact hi (Finset.mem_image_of_mem _ (mem_edgeStarts.mpr (.inl hz)))
    have hi₁ : i + k ∉ A.image q := by
      rintro hi₁
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hi₁
      have he' : q (z - edgeStep j) = i := by
        apply add_right_cancel (b := k)
        rwa [show q (z - edgeStep j) + k = q ((z - edgeStep j) + edgeStep j) from
          (hqstep _ j).symm, sub_add_cancel]
      exact hi (Finset.mem_image.mpr ⟨z - edgeStep j,
        mem_edgeStarts.mpr (.inr (by rwa [sub_add_cancel])), he'⟩)
    simp [f, hoff i hi₀, hoff _ hi₁]
  change _ = ∑ i, f i
  rw [← sum_periodic_support q hs f hf]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [bondValue_apply, target, ← place_step, hξ, hη z (edgeStart_mem_neighbourhood hz),
    hη (z + edgeStep j) (edgeEnd_mem_neighbourhood hz), hqstep, f, k]

theorem vertical_change_address (q : Sweep.Site → Flat.Section b d) {s : Finset Bit}
    (hq : Set.InjOn q (↑(s.image Prod.fst)))
    {ξ η : SpinConfiguration 2} {u w v : Flat.Section b d → Spin 2}
    (hξ : ∀ z, ξ (place z) = u (q z))
    (hη : ∀ z ∈ s.image Prod.fst, η (place z) = w (q z))
    (hv : ∀ z, ξ (place z + Pi.single 0 1) = v (q z))
    (hoff : ∀ i ∉ (s.image Prod.fst).image q, w i = u i) :
    (∑ z ∈ area s, ⟪(η z).val - (ξ z).val, (ξ (z + Pi.single 0 1)).val⟫_ℝ) =
      verticalEnergy w v - verticalEnergy u v := by
  let f (i : Flat.Section b d) := ⟪(w i).val - (u i).val, (v i).val⟫_ℝ
  have hf : ∀ i ∉ (s.image Prod.fst).image q, f i = 0 := fun i hi => by simp [f, hoff i hi]
  rw [verticalEnergy, verticalEnergy, ← Finset.sum_sub_distrib]
  simp only [← inner_sub_left]
  change _ = ∑ i, f i
  rw [← sum_periodic_support q hq f hf, area_eq_image,
    Finset.sum_image (g := place) (fun _ _ _ _ h => place_inj h)]
  exact Finset.sum_congr rfl fun z hz => by simp only [f, hξ, hη z hz, hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
