module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Contract
import Mathlib.Tactic

/-! The Casimir equation on a traceless tensor written in matrix units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

/-- The total matrix-unit square has eigenvalue c+n on a traceless copy. -/
def Eigen (x : Tensor N (Fin n)) (c : ℝ) : Prop :=
  ∀ p, ∑ i, ∑ j, E i j (E j i x) p = ((c:ℂ) + n) * x p

theorem ordered_square (hR : IsType R) (hc : HasCasimir R c) (v : Carrier d) :
    (∑ i, ∑ j, Casimir.D hR i j (Casimir.D hR i j v)) = -((c:ℂ) • v) - (c:ℂ) • v := by
  have h := Casimir.equation hR hc v
  rw [Casimir.ordered (fun i j => Casimir.D hR i j (Casimir.D hR i j v))]
  · rw [← h, sub_eq_add_neg, neg_neg]
  · intro i
    simp [Casimir.D_self]
  intro i j
  simp [Casimir.D_swap hR i j]

theorem matrix_square (x : Tensor N (Fin n)) (hx : Degree.Traceless x)
    (p : Fin n → Fin N) :
    (∑ i, ∑ j, (E j i (E j i x) p - E j i (E i j x) p -
      (E i j (E j i x) p - E i j (E i j x) p))) =
      2 * ((n:ℂ) * x p - ∑ i, ∑ j, E i j (E j i x) p) := by
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun i j => E j i (E j i x) p),
    sum_comm (f := fun i j => E j i (E i j x) p), contract_sum hx]
  ring

theorem eigen (hR : IsType R) (hc : HasCasimir R c)
    {F : Carrier d →ₗ[ℂ] Tensor N (Fin n)} (hF : ∀ g v, F (R g v) = rotate g (F v))
    (v : Carrier d) (hx : Degree.Traceless (F v)) : Eigen (F v) c := by
  intro p
  have h := congrArg (fun w => F w p) (ordered_square hR hc v)
  simp only [map_sum, Finset.sum_apply, E_generator hR hF, E_sub, Pi.sub_apply, map_sub,
    map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [matrix_square (F v) hx] at h
  linear_combination -h / 2

theorem exists_eigen (hR : IsType R) (hc : HasCasimir R c) :
    ∃ x : Tensor N (Fin (Degree.least hR)), x ≠ 0 ∧ Eigen x c := by
  obtain ⟨F, hi, he, hx⟩ := Degree.exists_embedding hR
  obtain ⟨v, hv⟩ := Casimir.unit d
  refine ⟨F v, ?_, eigen hR hc he v (hx v)⟩
  intro h
  have hv0 := hi (h.trans (map_zero F).symm)
  simp [hv0] at hv

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
