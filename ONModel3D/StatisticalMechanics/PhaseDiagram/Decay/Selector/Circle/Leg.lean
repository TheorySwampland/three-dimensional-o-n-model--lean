module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Rule

/-! Labels with complex colour vectors. One label is joined to one of the others, and the
bridge carries half of the bilinear product of the two vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open Graph.Bridge
open MvPolynomial (X C pderiv)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq ι] {N : ℕ+}
  {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ}

/-- The label with the colour vector `w` at the site `y`. -/
def leg (w : Fin N → ℂ) (y : I) : Field I N := ∑ a, C (w a) * X (y, a)

/-- A product of labels. -/
def legs (w : ι → Fin N → ℂ) (x : ι → I) (s : Finset ι) : Field I N := ∏ k ∈ s, leg (w k) (x k)

omit [Fintype I] in
theorem pderiv_leg (w : Fin N → ℂ) (y z : I) (a : Fin N) :
    pderiv (z, a) (leg w y) = C (if y = z then w a else 0) := by
  rw [leg, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne
      fun he => hb (congrArg Prod.snd he), mul_zero], MvPolynomial.pderiv_C_mul]
  by_cases h : y = z
  · rw [h, MvPolynomial.pderiv_X_self, ite_eq_left rfl, mul_one]
  · rw [MvPolynomial.pderiv_X_of_ne fun he => h (congrArg Prod.fst he), ite_eq_right h, map_zero,
      mul_zero]

omit [Fintype I] in
theorem pderiv_legs (w : ι → Fin N → ℂ) (x : ι → I) (s : Finset ι) (z : I) (a : Fin N) :
    pderiv (z, a) (legs w x s) =
      ∑ k ∈ s, C (if x k = z then w k a else 0) * legs w x (s.erase k) := by
  induction s using Finset.induction_on with
  | empty => simp [legs]
  | insert k s hk ih =>
    have hs : legs w x (insert k s) = leg (w k) (x k) * legs w x s := Finset.prod_insert hk
    rw [hs, Derivation.leibniz, ih, pderiv_leg, Finset.sum_insert hk, Finset.erase_insert hk,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun l hl => ?_)
    have hkl : k ∉ s.erase l := fun h => hk (Finset.mem_of_mem_erase h)
    have he : (insert k s).erase l = insert k (s.erase l) :=
      Finset.erase_insert_of_ne fun h => hk (h ▸ hl)
    rw [he, show legs w x (insert k (s.erase l)) = leg (w k) (x k) * legs w x (s.erase l) from
      Finset.prod_insert hkl]
    ring

/-- The rule for one label with a colour vector. -/
theorem pull_leg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (w₀ : Fin N → ℂ) (y : I) (w : ι → Fin N → ℂ) (x : ι → I) (s : Finset ι) :
    full u v hJ i j (leg w₀ y * legs w x s) q = ∑ k ∈ s, 1 / 2 * (w₀ ⬝ᵥ w k) *
      ∫ T, left q (full u v hJ i j (legs w x (s.erase k))) T ∂link u v hJ y (x k) := by
  let A (k : ι) (z : I) : ℂ :=
    ∫ T, left q (full u v hJ i j (legs w x (s.erase k))) T ∂link u v hJ y z
  have h1 (a : Fin N) (z : I) : ∫ T, left q (full u v hJ i j (pderiv (z, a) (legs w x s))) T
      ∂link u v hJ y z = ∑ k ∈ s, (if x k = z then w k a else 0) * A k z := by
    have hl (T : I → ℝ) : left q (full u v hJ i j (pderiv (z, a) (legs w x s))) T =
        ∑ k ∈ s, (if x k = z then w k a else 0) *
          left q (full u v hJ i j (legs w x (s.erase k))) T := by
      rw [pderiv_legs]
      by_cases hT : T ∈ below q
      · simp only [left, indicator_of_mem hT, full_sum, full_smul]
      · simp only [left, indicator_of_notMem hT, mul_zero, Finset.sum_const_zero]
    simp only [hl]
    rw [integral_finsetSum _ fun k _ => (integrable_left h hJ hq hQ y z _).const_mul _]
    simp only [integral_const_mul, A]
  have he : leg w₀ y * legs w x s = ∑ a, C (w₀ a) * (X (y, a) * legs w x s) := by
    rw [leg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  simp only [he, full_sum, full_smul, pull_label h hJ hq hQ, h1]
  have h2 (a : Fin N) : ∑ z, ∑ k ∈ s, (if x k = z then w k a else 0) * A k z =
      ∑ k ∈ s, w k a * A k (x k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ (x k))]
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by simp only [A]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
