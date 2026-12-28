module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Polynomial

/-! # Tuples of sites in a magnetic monomial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian

variable {r k : ℕ}

/-- Uniform separation in the lattice sup metric. -/
def Spaced (δ : ℝ) (x : Fin k → ↥(shell r)) : Prop :=
  ∀ i j, i ≠ j → δ * r ≤ dist (x i).val (x j).val

namespace Monomial

/-- Evaluate just the tuples in a specified subset of the product annulus. -/
def sumOn (P : Monomial r) (Y : Finset (Fin P.degree → ↥(shell r))) : Observable :=
  fun σ => ∑ x ∈ Y, (∏ j, P.weight j (x j).val) * (∏ j, (σ (x j).val).val (P.color j))

open scoped Classical in
def trim (P : Monomial r) (δ : ℝ) : Observable :=
  P.sumOn (Finset.univ.filter (Spaced δ))

theorem field_shell (P : Monomial r) (j : Fin P.degree) (σ : SpinConfiguration 2) :
    Signal.field (box (18*r)) (P.weight j) (P.color j) σ =
      ∑ x : ↥(shell r), P.weight j x.val * (σ x.val).val (P.color j) := by
  let f := fun x : Site => P.weight j x * (σ x).val (P.color j)
  have hs : shell r ⊆ box (18*r) := Finset.sdiff_subset
  exact (Finset.sum_subset (f := f) hs (fun x _ hx => by
    simp only [f, P.support j x hx, zero_mul])).symm.trans (Finset.sum_attach (shell r) f).symm

theorem sumOn_univ (P : Monomial r) : P.sumOn Finset.univ = P.eval := by
  funext σ
  simp only [sumOn, eval, field_shell, Fintype.prod_sum, Finset.prod_mul_distrib]

open scoped Classical in
theorem sub_trim (P : Monomial r) (δ : ℝ) :
    P.eval - P.trim δ = P.sumOn (Finset.univ.filter fun x => ¬Spaced δ x) := by
  funext σ
  rw [Pi.sub_apply, sub_eq_iff_eq_add, add_comm, ← P.sumOn_univ, trim]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (Spaced δ)
    (fun x => (∏ j, P.weight j (x j).val) * (∏ j, (σ (x j).val).val (P.color j)))).symm

end Monomial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
