module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Row

/-! # Integrating a word with two fixed magnetic displacements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion

namespace TwoPointRow

variable {n : ℕ} {p M : ℝ}

/-- The center occupies the first coordinate. -/
def product (p : ℝ) (v : Point 2) (z : Config 2 (n+1)) : ℝ :=
  ∏ i, twoVertex p v (z 0) (Fin.tail z) i

theorem product_measurable (p : ℝ) (v : Point 2) (n : ℕ) :
    Measurable (product p v (n := n)) := by
  unfold product twoVertex
  simp only [Fin.tail_def]
  fun_prop

theorem product_nonneg (p : ℝ) (v : Point 2) (z : Config 2 (n+1)) :
    0 ≤ product p v z :=
  Finset.prod_nonneg fun _ _ => twoVertex_nonneg _ _ _ _ _

/-- Insertion at the first spectator coordinate leaves the center fixed.
The factors of all later vertices are independent of this new point. -/
theorem product_insert (p : ℝ) (v u : Point 2) (z : Config 2 (n+1)) :
    product p v (Fin.insertNth (0 : Fin (n+1)).succ u z) =
      row p v (z 0) (Fin.tail z) u * product p v z := by
  have he : (Fin.insertNth (0 : Fin (n+1)).succ u z : Config 2 (n+2)) =
      Fin.cons (z 0) (Fin.cons u (Fin.tail z)) := by
    simpa only [Fin.cons_self_tail, Fin.insertNth_zero'] using
      Fin.insertNth_succ_cons (0 : Fin (n+1)) u (z 0) (Fin.tail z)
  rw [he]
  simp only [product, Fin.tail_cons, Fin.cons_zero]
  rw [Fin.prod_univ_succ]
  simp only [twoVertex, row, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, ite_true, ite_false, zero_add]

/-- The same finite measure may be used on the center and every spectator.
Its translated radial potentials control integrations at any order. -/
theorem product_integrable {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    (hp : 0 < p) (hc : OrderedControl (p/2) ρ M) (v : Point 2) (n : ℕ) :
    Integrable (product p v (n := n)) (Measure.pi (fun _ => ρ)) := by
  induction n with
  | zero =>
    unfold product
    simpa only [Fin.prod_univ_zero] using
      (integrable_const (μ := Measure.pi (fun _ : Fin 1 => ρ)) (1:ℝ))
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin (n+1) => ρ)
    let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Point 2)
      (0 : Fin (n+1)).succ).symm
    have he : MeasurePreserving π (ρ.prod ν) (Measure.pi (fun _ => ρ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => ρ) (0 : Fin (n+1)).succ).symm
    let F := product p v ∘ π
    have hF (u : Point 2) (z : Config 2 (n+1)) :
        F (u,z) = row p v (z 0) (Fin.tail z) u * product p v z := by
      simp only [F, Function.comp_apply, π, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, product_insert]
    have hm : Measurable F := (product_measurable p v (n+1)).comp he.measurable
    let C := (2:ℝ)^p * (((n+2:ℕ):ℝ)+2) * M
    have hnorm (u : Point 2) (z : Config 2 (n+1)) : ‖F (u,z)‖ = F (u,z) :=
      Real.norm_of_nonneg (product_nonneg _ _ _)
    apply (he.integrable_comp (product_measurable p v _).aestronglyMeasurable).mp
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_, ?_⟩
    · simp only [hF]
      exact (row_control hp hc v (z 0) (Fin.tail z)).1.mul_const _
    · simp only [hnorm]
      refine (ih.const_mul C).mono'
        hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have hpos (u : Point 2) : 0 ≤ F (u,z) := product_nonneg _ _ _
      rw [Real.norm_of_nonneg (integral_nonneg hpos)]
      simp only [hF, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (row_control hp hc v (z 0) (Fin.tail z)).2
        (product_nonneg _ _ _)

end TwoPointRow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
