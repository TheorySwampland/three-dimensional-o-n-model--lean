module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Random

/-! An individual estimate for every long tuple, with no supremum
over its index or its selected velocity axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior
open scoped Classical

namespace Trim

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Grid.Law} {n : ℕ} {M L : ℝ}

/-- A possibly nonuniform family of upper bounds on sampled long tuples. -/
def LongPrices (T : Grid.Table I) (ν : Grid.Law) (L : ℝ) (n : ℕ)
    (A : (Fin n → I) → (Fin n → Axis) → ℝ) : Prop :=
  ∀ i b, 0 ≤ A i b ∧ (Function.Injective i → ¬Chain.close T L n i →
    (∫ x, |derivative T ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)) ≤ A i b)

theorem LongPrices.integral {A : (Fin n → I) → (Fin n → Axis) → ℝ}
    (h : LongPrices T ν L n A) (hT : IntegrableTable ν T) :
    let F := fun x => Chain.longCost T ν (observed T x) L n
    Integrable F (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ x, F x ∂ν.toMeasure.prod (Grid.noise I)) ≤ totalCost I n A := by
  let f (x : Sample I) (i : Fin n → I) (b : Fin n → Axis) :=
    if Function.Injective i ∧ ¬Chain.close T L n i then |derivative T ν n i b x| else 0
  have hf : (fun x => Chain.longCost T ν (observed T x) L n) =
      (fun x => totalCost I n (f x)) := by
    funext x
    unfold Chain.longCost totalCost
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Function.Injective i ∧ ¬Chain.close T L n i
    · simp only [f,ite_eq_left hi,derivative]
    · simp only [f,ite_eq_right hi,Finset.sum_const_zero]
  rw [hf]
  refine totalCost_integral (f := f) ?_
  intro i b
  by_cases hi : Function.Injective i ∧ ¬Chain.close T L n i
  · simp only [f,ite_eq_left hi]
    exact ⟨(hT n i b).abs,(h i b).2 hi.1 hi.2⟩
  · simp only [f,ite_eq_right hi,integral_zero]
    exact ⟨integrable_const _,(h i b).1⟩

theorem long_point {A : (Fin 2 → I) → (Fin 2 → Axis) → ℝ}
    {B : (Fin 3 → I) → (Fin 3 → Axis) → ℝ} (p : Part) (hT : IntegrableTable ν T)
    (hc : T.pos T.root = 0) (hM : 1 ≤ M) (hle : L ≤ M)
    (h₂ : LongPrices T ν L 2 A) (h₃ : LongPrices T ν L 3 B) :
    (∫ σ, |Grid.root ν M p T σ - Grid.root ν L p T σ| ∂ν.toMeasure) ≤
      4096 * M ^ 3 * (totalCost I 2 A + totalCost I 3 B) := by
  obtain ⟨hi,hi'⟩ := h₂.integral hT
  obtain ⟨hj,hj'⟩ := h₃.integral hT
  have hp : 0 ≤ M := zero_le_one.trans hM
  have hd := ((hT.strain M p).sub (hT.strain L p)).abs
  refine (root_dist (Function.Embedding.refl I) hT hT L M p).trans ?_
  refine (integral_mono hd ((hi.add hj).const_mul (4096 * M ^ 3)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply,Grid.strain]
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (long_le ν p hc hM hle _ 2) (long_le ν p hc hM hle _ 3))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
