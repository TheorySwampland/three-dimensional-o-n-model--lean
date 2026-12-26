module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Backward

/-! Summing the triangular third derivative bound over a row gives the
finite Riccati inequality for a translation-invariant defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Set

variable {V : Type} [Fintype V]

def roots (D : V → V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  ∑ y, Real.sqrt (D x y t)

def row (D : V → V → ℝ → ℝ) (x : V) (ε t : ℝ) : ℝ :=
  ∑ y, regular (D x y) ε t

def link (D : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  ∑ z, Real.sqrt (D x z t) * Real.sqrt (D z y t)

/-- Conditions on the same-sign matrix in a homogeneous field. The triangle
controls its derivative after the charge scaling is removed. -/
structure Flow (D : V → V → ℝ → ℝ) : Prop where
  nonneg : ∀ x y t, 0 ≤ D x y t
  diff : ∀ x y, Differentiable ℝ (D x y)
  equal : ∀ x y t, roots D x t = roots D y t
  triangle : ∀ x y t, 0 < t →
    |deriv (D x y) t - 2 / t * D x y t| ≤ 2 * Real.sqrt (D x y t) * link D x y t

theorem link_nonneg (D : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : 0 ≤ link D x y t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem roots_nonneg (D : V → V → ℝ → ℝ) (x : V) (t : ℝ) : 0 ≤ roots D x t :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

namespace Flow

variable {D : V → V → ℝ → ℝ} (H : Flow D) {ε t : ℝ}

include H

theorem sum_link (x : V) (t : ℝ) : ∑ y, link D x y t = roots D x t ^ 2 := by
  rw [sq]
  unfold link
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ z, Real.sqrt (D x z t) * roots D z t = _
  conv_lhs => arg 2; ext z; rw [H.equal z x t]
  rw [← Finset.sum_mul]
  rfl

theorem root_bound (x : V) (hε : 0 ≤ ε) (ht : 0 < t) :
    roots D x t ≤ t * row D x ε t := by
  rw [row, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => root_le (H.nonneg x y t) hε ht

theorem row_pos (x : V) (hε : 0 < ε) (t : ℝ) : 0 < row D x ε t :=
  Finset.sum_pos' (fun y _ => (regular_pos (H.nonneg x y t) hε).le)
    ⟨x, Finset.mem_univ x, regular_pos (H.nonneg x x t) hε⟩

theorem row_deriv (x : V) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (row D x ε) (∑ y, deriv (regular (D x y) ε) t) t := by
  refine HasDerivAt.fun_sum (A := fun y => regular (D x y) ε) ?_
  exact fun y _ => (regular_deriv (H.diff x y t) (H.nonneg x y t) hε ht).differentiableAt.hasDerivAt

theorem row_riccati (x : V) (hε : 0 < ε) (ht : 0 < t) :
    -(t * row D x ε t ^ 2) ≤ deriv (row D x ε) t := by
  have hs := pow_le_pow_left₀ (roots_nonneg D x t) (H.root_bound x hε.le ht) 2
  have h1 : roots D x t ^ 2 / t ≤ t * row D x ε t ^ 2 := by
    rw [div_le_iff₀ ht]
    exact hs.trans_eq (by ring)
  refine le_trans (neg_le_neg h1) ?_
  rw [← H.sum_link x, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, (H.row_deriv x hε ht).deriv]
  simp only [← div_eq_mul_inv]
  exact Finset.sum_le_sum fun y _ => regular_lower (H.diff x y t) (H.nonneg x y t)
    hε ht (link_nonneg _ _ _ _) (H.triangle x y t ht)

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
