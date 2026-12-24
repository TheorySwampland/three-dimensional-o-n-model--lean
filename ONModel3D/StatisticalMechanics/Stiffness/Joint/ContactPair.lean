module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactCutoff
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Balance

/-! A local bilinear form of two vector tests which is of first order and
annihilates gradients in both slots. The commutator with a coordinate is of order
zero, and the form is recovered from its commutators. Their coefficients are
antisymmetric in all three indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (negativeLaplace)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- The bilinear forms `S i j` of the components of two vector tests. -/
structure IsPairForm (S : Fin 3 → Fin 3 → RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ)
    (U : Set (Point 2)) : Prop where
  isOpen : IsOpen U
  separated : ∀ (i j : Fin 3) (f g : RealTest), HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    tsupport (⇑f) ⊆ U → tsupport (⇑g) ⊆ U →
      Disjoint (tsupport (⇑f)) (tsupport (⇑g)) → S i j f g = 0
  left : ∀ (j : Fin 3) (g ψ : RealTest), ∑ i, S i j (axisDerivative i g) ψ = 0
  right : ∀ (i : Fin 3) (f g : RealTest), HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    tsupport (⇑f) ⊆ U → tsupport (⇑g) ⊆ U → ∑ j, S i j f (axisDerivative j g) = 0
  bound : ∀ a i j : Fin 3, ∃ D : ℝ, 0 < D ∧ ∀ (x : Point 2) (r M L : ℝ), 0 < r → 0 ≤ M → 0 ≤ L →
    ∀ f g : RealTest, (∀ y, ‖negativeLaplace f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) →
      (∀ y, r < ‖y - x‖ → f y = 0) → (∀ y, r < ‖y - x‖ → g y = 0) →
        |S i j (centered a (x a) f) g - S i j f (centered a (x a) g)| ≤ D * r^5 * M * L

/-- The commutator of a bilinear form with multiplication by a coordinate. -/
def commutator (T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ) (a : Fin 3) :
    RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ :=
  T ∘ₗ (coord a).toLinearMap - T.compl₂ (coord a).toLinearMap

theorem commutator_apply (T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ) (a : Fin 3) (f g : RealTest) :
    commutator T a f g = T (coord a f) g - T f (coord a g) := rfl

theorem commutator_centered (T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ) (a : Fin 3) (z : ℝ)
    (f g : RealTest) : commutator T a f g = T (centered a z f) g - T f (centered a z g) := by
  simp only [commutator_apply, centered, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply]
  ring

namespace IsPairForm

variable {S : Fin 3 → Fin 3 → RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U V : Set (Point 2)}
  (h : IsPairForm S U)

include h

theorem localForm (a i j : Fin 3) : LocalForm (commutator (S i j) a) U where
  separated f g hf hg hfu hgu hd := by
    rw [commutator_apply, h.separated i j _ g (compact_coord a hf) hg
      ((tsupport_coord_subset a f).trans hfu) hgu (hd.mono_left (tsupport_coord_subset a f)),
      h.separated i j f _ hf (compact_coord a hg) hfu ((tsupport_coord_subset a g).trans hgu)
      (hd.mono_right (tsupport_coord_subset a g)), sub_zero]
  bound := by
    obtain ⟨D,hD,H⟩ := h.bound a i j
    refine ⟨D,hD,fun x r M L hr hM hL f g h1 h2 h3 h4 => ?_⟩
    rw [commutator_centered (S i j) a (x a)]
    exact H x r M L hr hM hL f g h1 h2 h3 h4

/-- The form is a sum of its commutators with a derivative in the second slot. -/
theorem eq_sum (i j : Fin 3) {f g : RealTest} (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    S i j f g = ∑ b, commutator (S i b) j f (axisDerivative b g) := by
  have h1 := h.right i f (coord j g) hf (compact_coord j hg) hfu
    ((tsupport_coord_subset j g).trans hgu)
  have h2 := h.right i (coord j f) g (compact_coord j hf) hg
    ((tsupport_coord_subset j f).trans hfu) hgu
  have h3 (b : Fin 3) : S i b f (if b = j then g else 0) = if b = j then S i b f g else 0 := by
    split_ifs <;> simp
  simp only [axisDerivative_coord, map_add, Finset.sum_add_distrib, h3, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h1
  simp only [commutator_apply, Finset.sum_sub_distrib, h2]
  linarith only [h1]

variable {χ : RealTest} (hχ : IsCutoff χ V U) {θ : RealTest} (hθ : HasCompactSupport (⇑θ))
  (hv : tsupport (⇑θ) ⊆ V)

include hχ hθ hv

private theorem right_derivative (i j a k : Fin 3) :
    S i j θ (coord a (axisDerivative k χ)) = 0 :=
  h.separated i j _ _ hθ (compact_coord a (hχ.compact_derivative k)) (hv.trans hχ.subset_open)
    ((tsupport_coord_subset _ _).trans (hχ.subset_derivative k))
    ((hχ.disjoint_derivative k).mono hv (tsupport_coord_subset _ _))

private theorem left_derivative (i j a k : Fin 3) :
    S i j (coord a (axisDerivative k χ)) θ = 0 :=
  h.separated i j _ _ (compact_coord a (hχ.compact_derivative k)) hθ
    ((tsupport_coord_subset _ _).trans (hχ.subset_derivative k)) (hv.trans hχ.subset_open)
    ((hχ.disjoint_derivative k).mono hv (tsupport_coord_subset _ _)).symm

/-- A cutoff in the second slot is locally a gradient. -/
theorem right_cutoff (i b : Fin 3) : S i b θ χ = 0 := by
  have h1 := h.right i θ (coord b χ) hθ (compact_coord b hχ.compact) (hv.trans hχ.subset_open)
    ((tsupport_coord_subset b χ).trans hχ.subset)
  have h3 (k : Fin 3) : S i k θ (if k = b then χ else 0) = if k = b then S i k θ χ else 0 := by
    split_ifs <;> simp
  simpa only [axisDerivative_coord, map_add, h.right_derivative hχ hθ hv, add_zero, h3,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1

theorem left_cutoff (i b : Fin 3) : S i b χ θ = 0 := by
  have h1 := h.left b (coord i χ) θ
  have h3 (k : Fin 3) : S k b (if k = i then χ else 0) θ = if k = i then S k b χ θ else 0 := by
    split_ifs <;> simp
  simpa only [axisDerivative_coord, map_add, LinearMap.add_apply, h.left_derivative hχ hθ hv,
    add_zero, h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1

theorem commutator_right (j i b : Fin 3) :
    commutator (S i b) j θ χ = -S i b θ (coord j χ) := by
  rw [commutator_apply, h.right_cutoff hχ (compact_coord j hθ)
    ((tsupport_coord_subset j θ).trans hv), zero_sub]

theorem commutator_left (j i b : Fin 3) :
    commutator (S i b) j θ χ = S i b (coord j χ) θ := by
  have h1 := (h.localForm j i b).balance θ χ χ hχ.compact hχ.compact hχ.subset hχ.subset
  rw [hχ.mul_eq hv] at h1
  rw [h1, commutator_apply, h.left_cutoff hχ (compact_coord j hθ)
    ((tsupport_coord_subset j θ).trans hv), sub_zero]

/-- The coefficient is antisymmetric in the coordinate and the second component. -/
theorem swap_right (j i b : Fin 3) :
    commutator (S i b) j θ χ = -commutator (S i j) b θ χ := by
  rw [h.commutator_right hχ hθ hv, h.commutator_right hχ hθ hv, neg_neg]
  have h1 := h.right i θ (coord j (coord b χ)) hθ
    (compact_coord j (compact_coord b hχ.compact)) (hv.trans hχ.subset_open)
    ((tsupport_coord_subset j _).trans ((tsupport_coord_subset b χ).trans hχ.subset))
  have h2 (k : Fin 3) : S i k θ (coord j (coord b (axisDerivative k χ))) = 0 :=
    h.separated i k _ _ hθ (compact_coord j (compact_coord b (hχ.compact_derivative k)))
      (hv.trans hχ.subset_open) ((tsupport_coord_subset _ _).trans
        ((tsupport_coord_subset _ _).trans (hχ.subset_derivative k)))
      ((hχ.disjoint_derivative k).mono hv
        ((tsupport_coord_subset _ _).trans (tsupport_coord_subset _ _)))
  have h3 (k l : Fin 3) (g : RealTest) : S i k θ (if k = l then g else 0) =
      if k = l then S i k θ g else 0 := by split_ifs <;> simp
  have h4 (k : Fin 3) : S i k θ (coord j (if k = b then χ else 0)) =
      if k = b then S i k θ (coord j χ) else 0 := by split_ifs <;> simp
  simp only [axisDerivative_coord, map_add, h2, add_zero, h3, h4, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  linarith only [h1]

/-- The coefficient is antisymmetric in the coordinate and the first component. -/
theorem swap_left (j i b : Fin 3) :
    commutator (S i b) j θ χ = -commutator (S j b) i θ χ := by
  rw [h.commutator_left hχ hθ hv, h.commutator_left hχ hθ hv]
  have h1 := h.left b (coord j (coord i χ)) θ
  have h2 (k : Fin 3) : S k b (coord j (coord i (axisDerivative k χ))) θ = 0 :=
    h.separated k b _ _ (compact_coord j (compact_coord i (hχ.compact_derivative k))) hθ
      ((tsupport_coord_subset _ _).trans
        ((tsupport_coord_subset _ _).trans (hχ.subset_derivative k)))
      (hv.trans hχ.subset_open) ((hχ.disjoint_derivative k).mono hv
        ((tsupport_coord_subset _ _).trans (tsupport_coord_subset _ _))).symm
  have h3 (k l : Fin 3) (g : RealTest) : S k b (if k = l then g else 0) θ =
      if k = l then S k b g θ else 0 := by split_ifs <;> simp
  have h4 (k : Fin 3) : S k b (coord j (if k = i then χ else 0)) θ =
      if k = i then S k b (coord j χ) θ else 0 := by split_ifs <;> simp
  simp only [axisDerivative_coord, map_add, LinearMap.add_apply, h2, add_zero, h3, h4,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  linarith only [h1]

end IsPairForm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
