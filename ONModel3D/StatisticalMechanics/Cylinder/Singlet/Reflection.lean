module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Fixed
import Mathlib.Tactic

/-! Signed permutations of the transverse coordinate axes and their tensor invariants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

variable {J : Type} [Fintype J] [DecidableEq J] {v : Tensor N J}

/-- Each row has just one nonzero entry. Its sign need not be positive,
since the restriction uses the full orthogonal group. -/
theorem Fixed.signed (hv : Fixed v) (π : Equiv.Perm (Fin N)) (hπ : π 0 = 0)
    (s : Fin N → ℝ) (hs : ∀ k, s k * s k = 1) (h₀ : s 0 = 1) (i : J → Fin N) :
    v i = (∏ t, (s (i t) : ℂ)) * v (π ∘ i) := by
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k l => if π k = l then s k else 0
  have hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
    ext k l
    rw [Matrix.mul_apply, sum_eq_single_of_mem (π k) (mem_univ _)]
    · by_cases h : k = l
      · subst l
        simp [A, hs]
      · simp [A, h, Ne.symm h]
    · intro r _ hr
      simp [A, hr.symm]
  have hfix : (⟨A, hA⟩ : GroupO N) ∈ Restriction.H N := by
    intro k
    change A k 0 = _
    have e : π k = 0 ↔ k = 0 :=
      ⟨fun h => π.injective (h.trans hπ.symm), fun h => by rw [h, hπ]⟩
    by_cases h : k = 0
    · subst k
      simp [A, hπ, h₀]
    · simp [A, e, h]
  have h := congrFun (hv ⟨⟨A, hA⟩, hfix⟩) i
  rw [h, Degree.rotate_apply, sum_eq_single_of_mem (π ∘ i) (mem_univ _)]
  · simp [Degree.entry, A]
  · intro j _ hj
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hj
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ t) ?_) _
    change (A (i t) (j t) : ℂ) = 0
    change j t ≠ π (i t) at ht
    simp [A, ht.symm]

/-- A transverse coordinate occurring precisely once changes the sign
of the component under reflection in that axis. -/
theorem Fixed.vanish (hv : Fixed v) (i : J → Fin N) (t : J) (h₀ : i t ≠ 0)
    (h : ∀ r, r ≠ t → i r ≠ i t) : v i = 0 := by
  let s := fun k : Fin N => if k = i t then (-1 : ℝ) else 1
  have hs : ∀ k, s k * s k = 1 := by
    intro k
    by_cases hk : k = i t <;> simp [s, hk]
  have he := hv.signed (Equiv.refl _) rfl s hs (by simp [s, h₀.symm]) i
  rw [prod_eq_single_of_mem t (mem_univ _)] at he
  · change v i = (s (i t) : ℂ) * v i at he
    simp only [s, ite_eq_left rfl, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at he
    linear_combination he / 2
  · intro r _ hr
    simp [s, h r hr]

/-- The constant components on any two transverse axes coincide. -/
theorem Fixed.diagonal (hv : Fixed v) {k l : Fin N} (hk : k ≠ 0) (hl : l ≠ 0) :
    v (fun _ => k) = v (fun _ => l) := by
  have h := hv.signed (Equiv.swap k l) (Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm)
    (fun _ => 1) (by simp) rfl (fun _ => k)
  simpa [Function.comp_def] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
