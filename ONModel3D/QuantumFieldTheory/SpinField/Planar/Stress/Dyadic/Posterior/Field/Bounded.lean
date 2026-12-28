module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! Finite families of bounded observables have common posterior parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

private theorem controlled_bounded {A : ℝ} (ν : Law) {X : Observable}
    (hx : Measurable X) (hX : ∀ σ, |X σ| ≤ A) :
    Controlled ν 1 (Real.exp (A ^ 2)) X := by
  have hs (σ) : X σ ^ 2 ≤ A ^ 2 := sq_le_sq.mpr ((hX σ).trans (le_abs_self _))
  have hu : Integrable (fun σ => X σ ^ 2) ν.toMeasure :=
    (integrable_const _).mono_nonneg (hx.pow_const 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall hs)
  have he (σ) : Real.exp (1 * X σ ^ 2) ≤ Real.exp (A ^ 2) :=
    Real.exp_le_exp.mpr ((one_mul _).trans_le (hs σ))
  have ht : Integrable (fun σ => Real.exp (1 * X σ ^ 2)) ν.toMeasure :=
    (integrable_const _).mono_nonneg (measurable_const.mul (hx.pow_const 2)).exp.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall he)
  refine ⟨hx, hu, ?_, ht, ?_⟩
  · have ha := integral_mono hu (integrable_const _) hs
    rw [integral_const, probReal_univ, one_smul] at ha
    exact ha.trans (by linarith [Real.add_one_le_exp (A^2)])
  · simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono ht (integrable_const _) he)

private theorem field_bound {J : Type} [Fintype J] (X : J → Observable)
    (hX : ∀ j, IsBoundedObservable (X j)) : ∃ A : ℝ, ∀ j σ, |X j σ| ≤ A := by
  choose C hC using fun j => (hX j).2
  refine ⟨∑ j, |C j|, fun j σ => (hC j σ).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem memLp_sampleMixed_bounded {I : Type} [Fintype I] (ν : Law)
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (fun p => mixed ν S V (output S p) n i b) 2 (ν.toMeasure.prod (noise I)) := by
  obtain ⟨C, hC⟩ := field_bound S hS
  obtain ⟨D, hD⟩ := field_bound (fun t : I × Axis × Fin 2 => V t.1 t.2.1 t.2.2)
    (fun t => hV _ _ _)
  exact memLp_sampleMixed one_pos (Real.one_le_exp_iff.mpr (sq_nonneg (max C D)))
    (fun u => controlled_bounded ν (hS u).1 fun σ => (hC u σ).trans (le_max_left _ _))
    (fun k a j => controlled_bounded ν (hV k a j).1 fun σ =>
      (hD (k,a,j) σ).trans (le_max_right _ _)) n i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
