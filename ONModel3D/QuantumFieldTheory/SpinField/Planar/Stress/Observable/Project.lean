module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic

/-!
# Admissibility after cubic projection

The matrix element in an arbitrary direction uses the same fixed polarization
as the calibration. Projection preserves the exact support cube, the Borel
condition, boundedness and internal orthogonal invariance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {X : Observable}

/-- Matrix element with an arbitrary tensor in the rotated slot. -/
def projectAlong (c : Part) (A : Tensor) (X : Observable) : Observable :=
  projectCoefficient c • (fun σ => contraction (polarization c) (cubicAverage A X σ))

theorem projectAlong_polarization (c : Part) (X : Observable) :
    projectAlong c (polarization c) X = project c X :=
  (project_eq_cubicAverage c X).symm

theorem projectAlong_apply (c : Part) (A : Tensor) (X : Observable) (σ : SpinConfiguration 2) :
    projectAlong c A X σ = projectCoefficient c *
      ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
        X (σ ∘ signedPermutation π (direction ∘ s)) := by
  rw [projectAlong, Pi.smul_apply, smul_eq_mul, contraction_cubicAverage]

theorem project_projectAlong (c : Part) (A : Tensor) (X : Observable) :
    project c (projectAlong c A X) = projectAlong c A X := by
  rw [projectAlong, project_smul, (cubicAverage_covariant A X).project]

theorem IsBoundedObservable.reindex (hX : IsBoundedObservable X) (g : Site → Site) :
    IsBoundedObservable (fun σ => X (σ ∘ g)) := by
  have hm : Measurable (fun σ : SpinConfiguration 2 => σ ∘ g) :=
    Measurable.of_eval fun y => measurable_pi_apply (g y)
  obtain ⟨C, hC⟩ := hX.2
  exact ⟨hX.1.comp hm, C, fun σ => hC _⟩

theorem IsBoundedObservable.sum {ι : Type} [Fintype ι] (F : ι → Observable)
    (h : ∀ i, IsBoundedObservable (F i)) :
    IsBoundedObservable (fun σ => ∑ i, F i σ) := by
  choose C hC using fun i => (h i).2
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).1), ∑ i, C i, fun σ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i σ)

theorem IsBoundedObservable.projectAlong (hX : IsBoundedObservable X) (c : Part) (A : Tensor) :
    IsBoundedObservable (Fixed.projectAlong c A X) := by
  have h : IsBoundedObservable (fun σ => contraction (polarization c) (cubicAverage A X σ)) := by
    simp only [contraction_cubicAverage]
    refine IsBoundedObservable.sum _ fun π => IsBoundedObservable.sum _ fun s => ?_
    exact (hX.reindex (signedPermutation π (direction ∘ s))).smul _
  exact h.smul _

theorem IsBoundedObservable.project (hX : IsBoundedObservable X) (c : Part) :
    IsBoundedObservable (Fixed.project c X) := by
  rw [← projectAlong_polarization]
  exact hX.projectAlong _ _

theorem signedPermutation_mem_box (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    {r : ℕ} {x : Site} (hx : x ∈ box r) :
    signedPermutation π (direction ∘ s) x ∈ box r := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx (π i))
  cases h : s i <;> simp only [signedPermutation, Function.comp_apply, h, direction,
    Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] <;> omega

theorem projectAlong_dependsOn (c : Part) (A : Tensor) {r : ℕ}
    (hX : DependsOn X (box r : Set Site)) :
    DependsOn (projectAlong c A X) (box r : Set Site) := by
  intro σ τ h
  rw [projectAlong_apply, projectAlong_apply]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (_ * ·) (hX fun x hx => h _ (signedPermutation_mem_box π s hx))

theorem project_dependsOn (c : Part) {r : ℕ} (hX : DependsOn X (box r : Set Site)) :
    DependsOn (project c X) (box r : Set Site) := by
  rw [← projectAlong_polarization]
  exact projectAlong_dependsOn _ _ hX

theorem admissible_projectAlong (c : Part) (A : Tensor) {r : ℕ}
    (hX : IsBoundedObservable X) (hr : DependsOn X (box r : Set Site))
    (hO : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → X τ = X σ) :
    Admissible c (projectAlong c A X) := by
  have hb := hX.projectAlong c A
  refine ⟨hb.1, hb.2, ⟨r, projectAlong_dependsOn c A hr⟩, ?_, project_projectAlong _ _ _⟩
  intro O σ τ h
  rw [projectAlong_apply, projectAlong_apply]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (_ * ·) (hO O _ _ fun x => h (signedPermutation π (direction ∘ s) x))

theorem admissible_project (c : Part) {r : ℕ}
    (hX : IsBoundedObservable X) (hr : DependsOn X (box r : Set Site))
    (hO : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → X τ = X σ) :
    Admissible c (project c X) := by
  rw [← projectAlong_polarization]
  exact admissible_projectAlong c _ hX hr hO

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
