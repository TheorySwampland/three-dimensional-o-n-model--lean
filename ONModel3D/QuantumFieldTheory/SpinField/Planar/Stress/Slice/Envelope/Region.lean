module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope

/-! # Coordinate restrictions on a magnetic word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion
namespace TwoPointRow

variable {n N : ℕ} {p M : ℝ}

/-- The admissible positions of each spectator may depend on the center. -/
def region (A : Fin n → Set (Point 2 × Point 2)) : Set (Config 2 (n+1)) :=
  {z | ∀ i, (z 0, Fin.tail z i) ∈ A i}

theorem measurableSet_region {A : Fin n → Set (Point 2 × Point 2)}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (region A) := by
  unfold region
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hA i).preimage
    (show Measurable (fun z : Config 2 (n+1) => (z 0, Fin.tail z i)) from by
      simp only [Fin.tail_def]; fun_prop)

private theorem restricted_insert (A : Fin (n+1) → Set (Point 2 × Point 2))
    (p : ℝ) (v u : Point 2) (z : Config 2 (n+1)) :
    (region A).indicator (product p v) (Fin.insertNth (0 : Fin (n+1)).succ u z) =
      {w | (z 0, w) ∈ A 0}.indicator (row p v (z 0) (Fin.tail z)) u *
        (region (Fin.tail A)).indicator (product p v) z := by
  have he : (Fin.insertNth (0 : Fin (n+1)).succ u z : Config 2 (n+2)) =
      Fin.cons (z 0) (Fin.cons u (Fin.tail z)) := by
    simpa only [Fin.cons_self_tail, Fin.insertNth_zero'] using
      Fin.insertNth_succ_cons (0 : Fin (n+1)) u (z 0) (Fin.tail z)
  have hm : Fin.insertNth (0 : Fin (n+1)).succ u z ∈ region A ↔
      (z 0, u) ∈ A 0 ∧ z ∈ region (Fin.tail A) := by
    rw [he]
    simp only [region, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_def]
  simp only [Set.indicator, hm, Set.mem_ofPred_eq, product_insert]
  split_ifs <;> simp_all

/-- Independent row bounds multiply even when the restrictions move with the center. -/
theorem region_bound {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    (hp : 0 < p) (hc : OrderedControl (p/2) ρ M) (v : Point 2) (hn : n ≤ N)
    (A : Fin n → Set (Point 2 × Point 2)) (hA : ∀ i, MeasurableSet (A i))
    (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hb : ∀ i (x : Point 2) (k : ℕ), k ≤ N → ∀ y : Config 2 k,
      (∫ u in {w | (x, w) ∈ A i}, row p v x y u ∂ρ) ≤ C i) :
    (∫ z in region A, product p v z ∂Measure.pi (fun _ => ρ)) ≤
      ρ.real Set.univ * ∏ i, C i := by
  rw [← integral_indicator (measurableSet_region hA)]
  induction n with
  | zero =>
    have h : region A = Set.univ := by ext; simp [region]
    simp [h, product, integral_const, measureReal_def, Measure.pi_univ]
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin (n+1) => ρ)
    let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Point 2)
      (0 : Fin (n+1)).succ).symm
    have he : MeasurePreserving π (ρ.prod ν) (Measure.pi (fun _ => ρ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => ρ) (0 : Fin (n+1)).succ).symm
    let F := (region A).indicator (product p v) ∘ π
    let G := (region (Fin.tail A)).indicator (product p v)
    have hi : Integrable F (ρ.prod ν) :=
      (he.integrable_comp ((product_measurable p v _).indicator
        (measurableSet_region hA)).aestronglyMeasurable).mpr
        ((product_integrable hp hc v _).indicator (measurableSet_region hA))
    have hG : Integrable G ν :=
      (product_integrable hp hc v n).indicator (measurableSet_region (fun i => hA i.succ))
    have hs (z : Config 2 (n+1)) : (∫ u, F (u,z) ∂ρ) ≤ C 0 * G z := by
      have h₀ : MeasurableSet {w | (z 0, w) ∈ A 0} :=
        (hA 0).preimage (measurable_const.prodMk measurable_id)
      simp only [F, Function.comp_apply, π, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, restricted_insert, integral_mul_const, integral_indicator h₀]
      exact mul_le_mul_of_nonneg_right (hb 0 (z 0) n (by omega) (Fin.tail z))
        (Set.indicator_nonneg (fun _ _ => product_nonneg _ _ _) _)
    rw [← he.integral_comp' ((region A).indicator (product p v))]
    change (∫ u, F u ∂ρ.prod ν) ≤ _
    rw [integral_prod_symm F hi]
    refine (integral_mono hi.integral_prod_right (hG.const_mul (C 0)) hs).trans ?_
    rw [integral_const_mul, Fin.prod_univ_succ, mul_left_comm (ρ.real Set.univ)]
    exact mul_le_mul_of_nonneg_left (ih (by omega) (Fin.tail A) (fun i => hA i.succ)
      (Fin.tail C) (fun i => hC i.succ) (fun i => hb i.succ)) (hC _)

end TwoPointRow


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
