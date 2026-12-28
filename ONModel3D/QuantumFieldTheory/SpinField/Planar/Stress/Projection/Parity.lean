module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Kernel

/-!
# Magnetic parity of the mixed kernel

The subset of selected labels can consist of either real component,
or both together. Tensor slots do not contribute to the count.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

namespace Color

def selected (p : Fin 2 → Bool) : Fin 2 ⊕ Tensor → ℕ
  | .inl i => if p i then 1 else 0
  | .inr _ => 0

/-- Number of selected magnetic insertions in a mixed word. -/
def count {n : ℕ} (p : Fin 2 → Bool) (l : Fin n → Fin 2 ⊕ Tensor) : ℕ :=
  ∑ i, selected p (l i)

variable {n : ℕ}

theorem count_pure (l : Fin n → Fin 2) : count (fun _ => true) (.inl ∘ l) = n := by
  simp [count, selected]

theorem count_tensor (p : Fin 2 → Bool) (A : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    count p (Fin.cons (.inr A) l) = count p l := by
  simp [count, selected, Fin.sum_univ_succ]

theorem character (p : Fin 2 → Bool) (l : Fin n → Fin 2 ⊕ Tensor) :
    Splitting.character (coeff (fun i => !(p i))) l = (-1 : ℝ) ^ count p l := by
  unfold count Splitting.character
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases l i with
  | inl a =>
    change (direction (!p a) : ℝ) = (-1 : ℝ) ^ (if p a then 1 else 0 : ℕ)
    cases p a <;> norm_num [direction]
  | inr A => exact (pow_zero _).symm

theorem relabel_id : Splitting.relabel (Equiv.refl _) = id := by
  funext a
  cases a <;> rfl

theorem odd_moment {μ : FieldLaw 2} (ho : OrthogonalLaw μ) (f : Fin n → SpinTest 2)
    (hn : Odd n) : mixedMoment μ f = 0 := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have he (g : SpinTest 2) : R g = -g := SchwartzMap.ext fun _ => rfl
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp R) = μ := ho U
  have hc : Continuous (fun ω : Field 2 => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  have hi := integral_map (μ := μ.toMeasure) hR.measurable.aemeasurable hc.aestronglyMeasurable
  rw [← ProbabilityMeasure.toMeasure_map, hmap] at hi
  simp only [ContinuousLinearMap.comp_apply, he, map_neg, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, hn.neg_one_pow, neg_one_mul, integral_neg] at hi
  exact neg_eq_self.mp hi.symm

end Color

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {T : Insertion}

theorem IsConformalStressTensor.color_odd (h : IsConformalStressTensor μ K Δ B G T)
    (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (p : Fin 2 → Bool) (l : Fin n → Fin 2 ⊕ Tensor)
    (hp : Odd (Color.count p l)) (x : Config 2 n) (hx : Function.Injective x) :
    G n l x = 0 := by
  have he := h.color ho hm hk (Equiv.refl _) (fun i => !(p i)) l x hx
  rw [Color.character p l, Color.relabel_id, Function.id_comp, hp.neg_one_pow, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

theorem Color.kernel_odd (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (l : Fin n → Fin 2) (hn : Odd n)
    (x : Config 2 n) (hx : Function.Injective x) : K n l x = 0 := by
  have he := Color.kernel ho hm hk (Equiv.refl _) (fun _ => false) l x hx
  have hs : (∏ i, Color.coeff (fun _ => false) (l i)) = -1 := by
    simp [Color.coeff, direction, hn.neg_one_pow]
  rw [hs, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
