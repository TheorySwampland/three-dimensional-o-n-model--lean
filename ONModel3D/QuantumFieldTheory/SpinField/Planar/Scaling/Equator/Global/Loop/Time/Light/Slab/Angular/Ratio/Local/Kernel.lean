module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Geometry

/-! # Local dependence of a transfer entry ratio -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open NonGaussian (betaChi)

variable {n : ℕ} {b d : ℕ+}

/-- The sites themselves and their one-step horizontal neighbors in the periodic section. -/
def periodNeighbourhood (A : Finset (Flat.Section b d)) : Finset (Flat.Section b d) :=
  A ∪ (Finset.univ : Finset (Fin 2)).biUnion fun j =>
    A.image (· + sectionStep b d j) ∪ A.image (· - sectionStep b d j)

theorem subset_periodNeighbourhood (A : Finset (Flat.Section b d)) : A ⊆ periodNeighbourhood A :=
  Finset.subset_union_left

theorem mem_periodNeighbourhood {A : Finset (Flat.Section b d)} {i : Flat.Section b d} :
    i ∈ periodNeighbourhood A ↔
      i ∈ A ∨ ∃ j : Fin 2, i - sectionStep b d j ∈ A ∨ i + sectionStep b d j ∈ A := by
  simp only [periodNeighbourhood, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  apply or_congr_right
  refine exists_congr fun j => or_congr ?_ ?_
  · constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [add_sub_cancel_right]
    · intro h
      exact ⟨_, h, sub_add_cancel _ _⟩
  · constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [sub_add_cancel]
    · intro h
      exact ⟨_, h, add_sub_cancel_right _ _⟩

/-- Distance greater than one along the nearest-neighbor graph is symmetric. -/
theorem periodNeighbourhood_disjoint_swap {A B : Finset (Flat.Section b d)}
    (h : Disjoint A (periodNeighbourhood B)) : Disjoint B (periodNeighbourhood A) := by
  refine Finset.disjoint_left.mpr fun i hi hN => ?_
  rcases mem_periodNeighbourhood.mp hN with ha | ⟨j, hj | hj⟩
  · exact Finset.disjoint_left.mp h ha (subset_periodNeighbourhood B hi)
  · apply Finset.disjoint_left.mp h hj
    exact mem_periodNeighbourhood.mpr (.inr ⟨j, .inr (by rwa [sub_add_cancel])⟩)
  · apply Finset.disjoint_left.mp h hj
    exact mem_periodNeighbourhood.mpr (.inr ⟨j, .inl (by rwa [add_sub_cancel_right])⟩)

private abbrev sectionHalf (u : Flat.Layer n b d) : ℝ :=
  Kernel.half (B := Flat.Section b d) betaChi (canonical n) (· + (1, 0)) (· + (0, 1)) u

private abbrev sectionVertical (u v : Flat.Layer n b d) : ℝ :=
  Kernel.vertical betaChi (canonical n) u v

private theorem sectionHalf_pos (u : Flat.Layer n b d) : 0 < sectionHalf u := by
  exact Finset.prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem sectionVertical_pos (u v : Flat.Layer n b d) : 0 < sectionVertical u v := by
  exact Finset.prod_pos fun _ _ => Real.exp_pos _

theorem layer_entry_ne_zero (u v : Flat.Layer n b d) : Flat.layer n b d u v ≠ 0 := by
  let _ : DecidableEq (Flat.Section b d) := fun _ _ => Classical.propDecidable _
  apply Complex.ofReal_ne_zero.mpr
  rw [Kernel.transfer]
  exact (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (mul_pos (mul_pos (sectionHalf_pos u) (sectionVertical_pos u v)) (sectionHalf_pos v))).ne'

private theorem layer_quotient (u w v : Flat.Layer n b d) :
    Flat.layer n b d w v / Flat.layer n b d u v =
      (↑((sectionHalf w / sectionHalf u) * (sectionVertical w v / sectionVertical u v)) : ℂ) := by
  simp only [Flat.layer, Kernel.complexTransfer, Matrix.map_apply, Kernel.transfer, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  let _ : DecidableEq (Flat.Section b d) := fun _ _ => Classical.propDecidable _
  have hc : (Fintype.card (Flat.Layer n b d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ (inv_ne_zero hc), mul_div_mul_right _ _ (sectionHalf_pos v).ne',
    mul_div_mul_comm]

/-- A transfer ratio for rewriting a set of sites depends only on the
bottom records in its one-step neighborhood and the top records on the set. -/
theorem layer_quotient_local {A : Finset (Flat.Section b d)} {u u' w w' v v' : Flat.Layer n b d}
    (hu : ∀ i ∈ periodNeighbourhood A, u i = u' i)
    (hw : ∀ i ∈ periodNeighbourhood A, w i = w' i)
    (hv : ∀ i ∈ A, v i = v' i)
    (hoff : ∀ i ∉ A, w i = u i) (hoff' : ∀ i ∉ A, w' i = u' i) :
    Flat.layer n b d w v / Flat.layer n b d u v =
      Flat.layer n b d w' v' / Flat.layer n b d u' v' := by
  rw [layer_quotient, layer_quotient]
  apply congrArg Complex.ofReal
  apply congrArg₂ (· * ·)
  · have hbond (j : Fin 2) (i : Flat.Section b d) :
        Kernel.bond (betaChi / 2) (canonical n (w i)) (canonical n (w (i + sectionStep b d j))) /
          Kernel.bond (betaChi / 2) (canonical n (u i)) (canonical n (u (i + sectionStep b d j))) =
        Kernel.bond (betaChi / 2) (canonical n (w' i)) (canonical n (w' (i + sectionStep b d j))) /
          Kernel.bond (betaChi / 2) (canonical n (u' i)) (canonical n (u' (i + sectionStep b d j))) := by
      by_cases h : i ∈ A ∨ i + sectionStep b d j ∈ A
      · have hi : i ∈ periodNeighbourhood A := mem_periodNeighbourhood.mpr
          (h.imp_right fun hi => ⟨j, .inr hi⟩)
        have hj : i + sectionStep b d j ∈ periodNeighbourhood A :=
          mem_periodNeighbourhood.mpr (h.elim (fun hi => .inr ⟨j, .inl (by rwa [add_sub_cancel_right])⟩)
            Or.inl)
        rw [hu i hi, hu _ hj, hw i hi, hw _ hj]
      · push Not at h
        rw [hoff i h.1, hoff _ h.2, hoff' i h.1, hoff' _ h.2]
        exact (div_self (Real.exp_pos _).ne').trans (div_self (Real.exp_pos _).ne').symm
    simp only [sectionHalf, Kernel.half, ← Finset.prod_div_distrib, mul_div_mul_comm]
    exact Finset.prod_congr rfl fun i _ => congrArg₂ (· * ·) (hbond 0 i) (hbond 1 i)
  · simp only [sectionVertical, Kernel.vertical, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · have hN := subset_periodNeighbourhood A hi
      rw [hu i hN, hw i hN, hv i hi]
    · rw [hoff i hi, hoff' i hi]
      exact (div_self (Real.exp_pos _).ne').trans (div_self (Real.exp_pos _).ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
