module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases

/-!
# Restriction to a smaller window

Expand the cumulant of four nonnegative multiples of the original tests.
Every term has the same weak sign, so equality passes to the term with
all four tests replaced by smaller nonnegative windows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open Critical MeasureTheory QFTInfra.Foundation

variable {μ : FieldLaw 2} {S : MomentFamily 2}

/-- The sign on quartets extends to the boundary of the nonnegative cone.
Any zero slot kills the fourth moment and all three pairings. -/
theorem nonpos_of_nonneg {e : SpinSpace 2}
    (hn : ∀ f, IsQuartet f → fourthCumulant μ e f ≤ 0)
    (f : Fin 4 → RealTest) (hf : ∀ j x, 0 ≤ f j x) : fourthCumulant μ e f ≤ 0 := by
  by_cases h : ∀ j, f j ≠ 0
  · exact hn f (fun j => ⟨h j, hf j⟩)
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hz : directionalTest e (f j) = 0 := by rw [hj, directionalTest, map_zero]
  have hp (ω : Field 2) : (∏ k, ω (directionalTest e (f k))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz, map_zero])
  simp only [fourthCumulant, hp, integral_zero]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> simp [wickSum, hz]

private def productReadout (i : Fin 2) (n : ℕ) (ω : Field 2) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  let T : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
    (fun _ => ω.toLinearMap.comp T.toLinearMap)

private def axisMoment (hm : RepresentsMoments μ S) (i : Fin 2) (n : ℕ) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ where
  toFun f := mixedMoment μ (fun j => componentTest i (f j))
  map_update_add' := by
    intro _ f j u v
    refine Eq.trans ?_ (integral_add (hm n (fun _ => i) (Function.update f j u)).1
      (hm n (fun _ => i) (Function.update f j v)).1)
    exact integral_congr_ae (ae_of_all _ fun ω =>
      (productReadout i n ω).map_update_add f j u v)
  map_update_smul' := by
    intro _ f j c u
    refine Eq.trans ?_ (integral_smul c (fun ω : Field 2 =>
      ∏ k, ω (componentTest i (Function.update f j u k))))
    exact integral_congr_ae (ae_of_all _ fun ω =>
      (productReadout i n ω).map_update_smul f j c u)

private def pairing (m : (Fin 2 → RealTest) →ₘₗ[ℝ] ℝ) (σ : Equiv.Perm (Fin 4)) :
    (Fin 4 → RealTest) →ₘₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.compMultilinearMap
    ((m.domCoprod m).domDomCongr (finSumFinEquiv.trans σ))

private theorem pairing_apply (m : (Fin 2 → RealTest) →ₘₗ[ℝ] ℝ)
    (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → RealTest) :
    pairing m σ f = m ![f (σ 0), f (σ 1)] * m ![f (σ 2), f (σ 3)] := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv.trans σ
  change m (fun j => f (e (.inl j))) * m (fun j => f (e (.inr j))) = _
  congr 2 <;> funext j <;> fin_cases j <;> rfl

/-- The same label in every slot gives a multilinear cumulant without any
assumption about the separation of the four supports. -/
theorem exists_fourth_multilinear (hm : RepresentsMoments μ S) (i : Fin 2) :
    ∃ T : (Fin 4 → RealTest) →ₘₗ[ℝ] ℝ, ∀ f,
      T f = fourthCumulant μ (EuclideanSpace.single i 1) f := by
  let P := pairing (axisMoment hm i 2)
  refine ⟨axisMoment hm i 4 -
    (P (Equiv.refl _) + P (Equiv.swap 1 2) + P ((Equiv.swap 1 2).trans (Equiv.swap 2 3))), ?_⟩
  intro f
  have hp (a b : RealTest) : axisMoment hm i 2 ![a,b] =
      ∫ ω, ω (componentTest i a) * ω (componentTest i b) ∂μ.toMeasure := by
    change (∫ ω, ∏ j, ω (componentTest i (![a,b] j)) ∂μ.toMeasure) = _
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [P, sub_apply, add_apply, pairing_apply, hp]
  rfl

private theorem exists_envelope {f g : RealTest} (hf : ∀ x, 0 ≤ f x)
    (hc : HasCompactSupport ⇑g) (hs : tsupport ⇑g ⊆ {x | 0 < f x}) :
    ∃ c : ℝ, ∀ x, g x ≤ (c • f) x := by
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image
    (g.continuous.continuousOn.div f.continuous.continuousOn (fun _ hx => (hs hx).ne'))
  refine ⟨max B 0, fun x => ?_⟩
  rw [smul_apply, smul_eq_mul]
  by_cases hx : x ∈ tsupport ⇑g
  · exact (div_le_iff₀ (hs hx)).mp ((hB ⟨x,hx,rfl⟩).trans (le_max_left B 0))
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact mul_nonneg (le_max_right _ _) (hf x)

/-- A quartet giving equality forces equality on compact nonnegative
windows inside its four open positivity sets. Zero windows are allowed. -/
theorem zero_of_subwindow (hm : RepresentsMoments μ S) (i : Fin 2)
    (hn : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f ≤ 0)
    {f : Fin 4 → RealTest} (hf : IsQuartet f)
    (hz : fourthCumulant μ (EuclideanSpace.single i 1) f = 0)
    (g : Fin 4 → RealTest) (hg : ∀ j x, 0 ≤ g j x)
    (hc : ∀ j, HasCompactSupport ⇑(g j))
    (hs : ∀ j, tsupport ⇑(g j) ⊆ {x | 0 < f j x}) :
    fourthCumulant μ (EuclideanSpace.single i 1) g = 0 := by
  obtain ⟨T, hT⟩ := exists_fourth_multilinear hm i
  choose c he using fun j => exists_envelope (hf j).2 (hc j) (hs j)
  let h : Fin 4 → RealTest := fun j => c j • f j - g j
  have hsum : T (h + g) = 0 := by
    have heq : h + g = fun j => c j • f j := funext fun j => sub_add_cancel _ _
    rw [heq, T.map_smul_univ, hT, hz, smul_zero]
  rw [T.map_add_univ] at hsum
  have hpiece (s : Finset (Fin 4)) : T (s.piecewise h g) ≤ 0 := by
    rw [hT]
    apply nonpos_of_nonneg hn
    intro j x
    by_cases hj : j ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
      exact sub_nonneg.mpr (he j x)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
      exact hg j x
  have hempty := (Finset.sum_eq_zero_iff_of_nonpos (fun s _ => hpiece s)).mp hsum
    ∅ (Finset.mem_univ _)
  rwa [Finset.piecewise_empty, hT] at hempty

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
