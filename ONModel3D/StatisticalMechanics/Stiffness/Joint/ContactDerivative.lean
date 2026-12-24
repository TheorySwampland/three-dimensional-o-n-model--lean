module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactPair
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Balance
import Mathlib.Tactic.FinCases

/-! The coefficients of a pair form vanish on derivatives, because in three
dimensions a totally antisymmetric coefficient has a single entry and the first
slot annihilates gradients. Hence the form does not change when both slots are
translated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- An array which is antisymmetric in three indices and has zero contraction of
the middle one with the last vanishes. -/
theorem alternating_zero {Λ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (h1 : ∀ j i b a, Λ j i b a = -Λ b i j a) (h2 : ∀ j i b a, Λ j i b a = -Λ i j b a)
    (h3 : ∀ j b, ∑ k, Λ j k b k = 0) (j i b a : Fin 3) : Λ j i b a = 0 := by
  have e1 (j i a) : Λ j i j a = 0 := by linarith only [h1 j i j a]
  have e2 (i b a) : Λ i i b a = 0 := by linarith only [h2 i i b a]
  have e3 (j i a) : Λ j i i a = 0 := by rw [h1, e2, neg_zero]
  have hc (j i b k : Fin 3) (hij : j ≠ i) (hib : i ≠ b) (hjb : j ≠ b) : k = i ∨ k = j ∨ k = b := by
    revert j i b k
    decide
  have main (j i b) (hij : j ≠ i) (hib : i ≠ b) (hjb : j ≠ b) : Λ j i b i = 0 := by
    have h := h3 j b
    rwa [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => ?_] at h
    rcases hc j i b k hij hib hjb with rfl | rfl | rfl
    · exact (hk rfl).elim
    · exact e2 _ _ _
    · exact e3 _ _ _
  by_cases hij : j = i
  · rw [hij, e2]
  by_cases hib : i = b
  · rw [hib, e3]
  by_cases hjb : j = b
  · rw [hjb, e1]
  rcases hc j i b a hij hib hjb with rfl | rfl | rfl
  · exact main j a b hij hib hjb
  · rw [h2, main i a b (Ne.symm hij) hjb hib, neg_zero]
  · rw [h1, h2, main i a j hib (Ne.symm hjb) (Ne.symm hij), neg_zero, neg_zero]

namespace IsPairForm

variable {S : Fin 3 → Fin 3 → RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U V : Set (Point 2)}
  (h : IsPairForm S U)

include h

theorem coefficient_derivative {χ : RealTest} (hχ : IsCutoff χ V U) {θ : RealTest}
    (hθ : HasCompactSupport (⇑θ)) (hv : tsupport (⇑θ) ⊆ V) (j i b a : Fin 3) :
    commutator (S i b) j (axisDerivative a θ) χ = 0 := by
  have hc (k : Fin 3) := compact_axisDerivative k hθ
  have hs (k : Fin 3) := (tsupport_axisDerivative_subset k θ).trans hv
  refine alternating_zero (Λ := fun j i b a => commutator (S i b) j (axisDerivative a θ) χ)
    (fun j i b a => h.swap_right hχ (hc a) (hs a) j i b)
    (fun j i b a => h.swap_left hχ (hc a) (hs a) j i b) (fun j b => ?_) j i b a
  have h1 (k : Fin 3) := h.commutator_right hχ (hc k) (hs k) j k b
  simp only [h1, Finset.sum_neg_distrib, neg_eq_zero]
  exact h.left b θ (coord j χ)

/-- A simultaneous derivative of both slots vanishes. -/
theorem derivative (i j a : Fin 3) {f g : RealTest} (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    S i j (axisDerivative a f) g + S i j f (axisDerivative a g) = 0 := by
  obtain ⟨V,χ,hkv,hχ⟩ := exists_cutoff h.isOpen (hf.isCompact.union hg.isCompact)
    (Set.union_subset hfu hgu)
  have hfv := Set.subset_union_left.trans hkv
  have hgv := Set.subset_union_right.trans hkv
  have hs (a : Fin 3) (f : RealTest) := tsupport_axisDerivative_subset a f
  have hF (b : Fin 3) {p q : RealTest} (hp : HasCompactSupport (⇑p)) (hpu : tsupport (⇑p) ⊆ U)
      (hq : tsupport (⇑q) ⊆ V) :
      commutator (S i b) j p q = commutator (S i b) j (testMul p q) χ :=
    (h.localForm j i b).factor p q χ hp hχ.compact hpu hχ.subset fun x hx => hχ.one x (hq hx)
  rw [h.eq_sum i j (compact_axisDerivative a hf) hg ((hs a f).trans hfu) hgu,
    h.eq_sum i j hf (compact_axisDerivative a hg) hfu ((hs a g).trans hgu),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [axisDerivative_comm b a, hF b (compact_axisDerivative a hf) ((hs a f).trans hfu)
    ((hs b g).trans hgv), hF b hf hfu ((hs a _).trans ((hs b g).trans hgv)),
    ← LinearMap.add_apply, ← map_add, ← axisDerivative_testMul]
  exact h.coefficient_derivative hχ (hasCompactSupport_testMul_left hf _)
    ((tsupport_testMul_left _ _).trans hfv) j i b a

end IsPairForm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
