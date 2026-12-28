module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-!
# Locality and internal symmetry of the lattice template

All twelve sites lie in the radius-`R` cube. An internal orthogonal
transformation preserves each antipodal pairing before the cubic projection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling

theorem offset_mem_box (m : ℕ) (k : Fin 3) (s : Bool) : offset m k s ∈ box m := by
  have hne : (axes k).1 ≠ (axes k).2 :=
    (show ∀ j : Fin 3, (axes j).1 ≠ (axes j).2 by decide) k
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  by_cases hi : i = (axes k).1
  · subst i
    simp [offset, hne]
  by_cases hj : i = (axes k).2
  · cases s <;> simp [offset, hj, direction, hne.symm]
  · simp [offset, hi, hj]

theorem neg_offset_mem_box (m : ℕ) (k : Fin 3) (s : Bool) : -offset m k s ∈ box m := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (offset_mem_box m k s) i)
  exact ⟨neg_le_neg hi.2, neg_le.mp hi.1⟩

theorem template_dependsOn (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor) :
    DependsOn (template Δ B z R A) (box R.val : Set Site) := by
  intro σ τ h
  dsimp only [template, stress]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [zero_add, zero_sub, h _ (offset_mem_box _ k s), h _ (neg_offset_mem_box _ k s)]

theorem template_orthogonal (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ τ : SpinConfiguration 2)
    (h : ∀ x, (τ x).val = O (σ x).val) :
    template Δ B z R A τ = template Δ B z R A σ := by
  simp only [template, stress, h, O.inner_map_map]

theorem admissible_template_of_project (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (c : Part)
    (hp : project c (template Δ B z R (polarization c)) = template Δ B z R (polarization c)) :
    Admissible c (template Δ B z R (polarization c)) := by
  have hb := template_bounded Δ B z R (polarization c)
  exact ⟨hb.1, hb.2, ⟨R.val, template_dependsOn _ _ _ _ _⟩,
    template_orthogonal Δ B z R (polarization c), hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
