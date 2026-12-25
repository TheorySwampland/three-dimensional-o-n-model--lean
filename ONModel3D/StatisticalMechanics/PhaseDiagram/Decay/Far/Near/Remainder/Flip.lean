module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Order
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Planar tables are symmetric under the exchange of the two signs, so a chain may also
start at a negative label, traceaxis/active.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder

open MeasureTheory MvPolynomial
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E) {q : I → ℝ}

/-- The exchange of positive and negative labels. -/
def flip : Duration.Cut.Poly I →ₐ[ℝ≥0] Duration.Cut.Poly I := rename Sum.swap

omit [Fintype I] in
theorem flip_flip (f : Duration.Cut.Poly I) : flip (flip f) = f := by
  rw [flip, rename_rename, show (Sum.swap ∘ Sum.swap : I ⊕ I → I ⊕ I) = id from
    funext Sum.swap_swap, rename_id_apply]

theorem tagged_symm (q : I → ℝ) (p n : I → ℕ) : Sector.tagged g q p n = Sector.tagged g q n p := by
  have h := XY.Current.fourier_inv g.charge (g.weaken q)
    (XY.Current.monomial XY.evaluation n / XY.Current.monomial XY.evaluation p)
  rw [XY.fourier, XY.fourier, inv_div] at h
  have h1 := (div_left_inj₀ (XY.partition_pos g.charge (g.weaken q) 1).ne').mp h
  rw [Sector.tagged, Sector.tagged, h1]
  ring

theorem value_flip (f : Duration.Cut.Poly I) : value g (flip f) = value g f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [flip, rename_monomial, value_monomial, value_monomial]
    refine congrArg (c • ·) (funext fun q => ?_)
    have h1 (x : I) : (m.mapDomain Sum.swap) (Sum.inl x) = m (Sum.inr x) :=
      Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm I I) m (Sum.inl x)
    have h2 (x : I) : (m.mapDomain Sum.swap) (Sum.inr x) = m (Sum.inl x) :=
      Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm I I) m (Sum.inr x)
    simp only [atom, h1, h2]
    rw [tagged_symm]
  | add f h hf hh => rw [map_add, map_add, map_add, hf, hh]

variable [DecidableEq I]

/-- A chain which starts at a negative label ends at one of the positive labels. -/
theorem pull_negative (hq : 0 ≤ q) (b : I) (f : Duration.Cut.Poly I) :
    value g (X (Sum.inr b) * f) q =
      ∑ c, act (bare g b c) (value g (pderiv (Sum.inl c) f)) q := by
  have h1 : X (Sum.inr b) * f = flip (X (Sum.inl b) * flip f) := by
    rw [map_mul, flip_flip, flip, rename_X]
    rfl
  rw [h1, value_flip, pull g hq]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : pderiv (Sum.inr c) (flip f) = flip (pderiv (Sum.inl c) f) :=
    pderiv_rename (f := Sum.swap) (Function.LeftInverse.injective Sum.swap_swap) (Sum.inl c) f
  rw [h2, value_flip]

/-- The double labels of both signs with nonnegative weights. -/
def twins (a : I → ℝ≥0) : Duration.Cut.Poly I := plus a + minus a

omit [DecidableEq I] in
theorem pderiv_negative (a : I → ℝ≥0) (b : I) :
    pderiv (Sum.inr b) (twins a) = C (2 * a b) * X (Sum.inr b) := by
  rw [twins, map_add, plus, minus, map_sum, map_sum, Finset.sum_eq_zero, zero_add,
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_self]
    simp only [smul_eq_mul, mul_one, map_mul, map_ofNat]
    ring
  · intro c _ hc
    rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_of_ne (by simpa using hc)]
    simp
  · intro c _
    rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_of_ne (by simp)]
    simp

omit [DecidableEq I] in
theorem pderiv_positive (a : I → ℝ≥0) (b : I) :
    pderiv (Sum.inl b) (twins a) = C (2 * a b) * X (Sum.inl b) := by
  rw [twins, map_add, plus, minus, map_sum, map_sum, add_comm, Finset.sum_eq_zero, zero_add,
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_self]
    simp only [smul_eq_mul, mul_one, map_mul, map_ofNat]
    ring
  · intro c _ hc
    rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_of_ne (by simpa using hc)]
    simp
  · intro c _
    rw [pderiv_C_mul, Derivation.leibniz, pderiv_X_of_ne (by simp)]
    simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder
end
