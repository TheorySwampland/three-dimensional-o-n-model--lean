module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Integral

/-! Disintegration of the counting measure for labelled insertions.
Repeated sites and bonds are allowed, including on a diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M R : ℕ}

theorem sum_positions (M R : ℕ) (F : (I → LatticeBond) → ℝ) :
    ∑ x ∈ positions I M R, F x = ∑ x : I → ↥(domain M R), F (fun i => (x i).val) := by
  symm
  refine Finset.sum_bij (fun x _ i => (x i).val) (fun x _ =>
    Fintype.mem_piFinset.mpr fun i => (x i).property) ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ y _ h => funext fun i => Subtype.ext (congrFun h i)
  · exact fun x hx => ⟨fun i => ⟨x i, Fintype.mem_piFinset.mp hx i⟩,
      Finset.mem_univ _, rfl⟩

theorem mass_additive {A : Type} (M R : ℕ) (s : Finset A)
    (F : A → (I → LatticeBond) → ℝ) :
    mass M R (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mass M R (F i) := by
  simp only [mass]
  rw [Finset.sum_comm, Finset.sum_div]

private theorem factor {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (e : X ≃ A × B) (F : A → ℝ) (G : B → ℝ) :
    ∑ x, F (e x).1 * G (e x).2 = (∑ i, F i) * (∑ j, G j) := by
  refine (e.sum_comp (fun p => F p.1 * G p.2)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem mass_split (M R : ℕ) (F : (I → LatticeBond) → ℝ)
    (G : (J → LatticeBond) → ℝ) :
    mass M R (fun x : I ⊕ J → LatticeBond => F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) =
      mass M R F * mass M R G := by
  simp only [mass, sum_positions, Fintype.card_sum, pow_add, div_mul_div_comm]
  exact congrArg (· / _) (factor (Equiv.sumArrowEquivProdArrow I J ↥(domain M R))
    (fun x => F (fun i => (x i).val)) (fun x => G (fun i => (x i).val)))

theorem mass_pair (M R : ℕ) (F : LatticeBond → LatticeBond → ℝ) :
    mass M R (fun x : Fin 2 → LatticeBond => F (x 0) (x 1)) =
      (∑ x ∈ domain M R, ∑ y ∈ domain M R, F x y) / ((R : ℝ)^3)^2 := by
  rw [mass, sum_positions, Fintype.card_fin]
  congr 1
  refine ((finTwoArrowEquiv ↥(domain M R)).sum_comp
    (fun p => F p.1.val p.2.val)).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort _ (fun x => ∑ y ∈ domain M R, F x y)

/-- The positions selected for the vacuum factors, relabelled by their
own finite ordinal. -/
def select (s : Finset I) (x : I → LatticeBond) (j : Fin s.card) : LatticeBond :=
  x (s.equivFin.symm j).val

private def split (s : Finset I) (A : Type) :
    (I → A) ≃ (Fin s.card → A) × (↥(sᶜ) → A) where
  toFun x := (fun j => x (s.equivFin.symm j).val, fun i => x i.val)
  invFun q i := if hi : i ∈ s then q.1 (s.equivFin ⟨i,hi⟩)
    else q.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  right_inv q := by
    apply Prod.ext
    · funext i
      simp [(s.equivFin.symm i).property]
    · funext i
      simp [Finset.mem_compl.mp i.property]

theorem mass_cut (M R : ℕ) (s : Finset I) (F : (Fin s.card → LatticeBond) → ℝ)
    (Y : LatticeBond → ℝ) :
    mass M R (fun x => F (select s x) * ∏ i ∈ sᶜ, Y (x i)) =
      mass M R F * ((∑ e ∈ domain M R, Y e) / (R : ℝ)^3)^(Fintype.card I - s.card) := by
  have h := factor (split s ↥(domain M R)) (fun x => F (fun i => (x i).val))
    (fun x => ∏ i : ↥(sᶜ), Y (x i).val)
  rw [← Fintype.prod_sum (fun _ : ↥(sᶜ) => fun e : ↥(domain M R) => Y e.val)] at h
  simp only [Finset.sum_coe_sort, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_compl] at h
  simp only [mass, sum_positions, Fintype.card_fin, div_pow, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (Finset.card_le_univ s)]
  simp_rw [← Finset.prod_coe_sort (sᶜ)]
  exact congrArg (· / _) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
