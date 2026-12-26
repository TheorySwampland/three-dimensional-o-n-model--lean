module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Damp

/-! Differentiating the quadratic weight in one real coordinate. Symmetry identifies
the two contributions to the gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness Large.Wick Finset Function

variable {V κ ι : Type*} [Fintype V] [Fintype κ] {B : V → Matrix κ κ ℝ}

/-- The on-site linear operator applied at one component of the field. -/
def row (B : V → Matrix κ κ ℝ) (p : V × κ) (ξ : V × κ → ℝ) : ℝ :=
  ∑ l, B p.1 p.2 l * ξ (p.1,l)

theorem tame_row_mul (B : V → Matrix κ κ ℝ) {f : (V × κ → ℝ) → ℝ} (hf : Tame (fun _ => 0) f)
    (p : V × κ) : Tame (fun _ => 0) fun ξ => row B p ξ * f ξ := by
  simp only [row, sum_mul, mul_assoc]
  exact Tame.sum (fun _ => le_rfl) _ fun l _ => (hf.coord_mul (p.1,l)).const_mul _

variable [DecidableEq V] [DecidableEq κ]

theorem hasDerivAt_cost (hB : ∀ x, (B x).PosSemidef) (p : V × κ) (ξ : V × κ → ℝ) :
    HasDerivAt (fun t => cost B (update ξ p t)) (2 * row B p ξ) (ξ p) := by
  obtain ⟨x,i⟩ := p
  have h (y : V) (k l : κ) :=
    ((hasDerivAt_update_apply ξ (x,i) (y,k) (ξ (x,i))).mul_const (B y k l)).fun_mul
      (hasDerivAt_update_apply ξ (x,i) (y,l) (ξ (x,i)))
  have hd := HasDerivAt.fun_sum (u := univ) fun y _ =>
    HasDerivAt.fun_sum (u := univ) fun k _ =>
      HasDerivAt.fun_sum (u := univ) fun l _ => h y k l
  refine hd.congr_deriv ?_
  simp only [update_eq_self, sum_add_distrib, ite_mul, mul_ite, zero_mul, one_mul, mul_zero, mul_one]
  simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ite_true, row]
  rw [two_mul]
  congr 1
  exact sum_congr rfl fun k _ => by rw [symmetric hB x k i, mul_comm]

theorem hasDerivAt_damp (hB : ∀ x, (B x).PosSemidef) (p : V × κ) (ξ : V × κ → ℝ) :
    HasDerivAt (fun t => damp B (update ξ p t)) (-(row B p ξ) * damp B ξ) (ξ p) := by
  have h := ((hasDerivAt_cost hB p ξ).neg.div_const 2).exp
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, update_eq_self, damp]
  ring

variable [DecidableEq ι]

theorem hasDerivAt_tilted (hB : ∀ x, (B x).PosSemidef) (c : ι → V × κ → ℝ)
    (l : V × κ → ℝ) (T : Finset ι) (p : V × κ) (ξ : V × κ → ℝ) :
    HasDerivAt (fun t => tilted B c l T (update ξ p t))
      ((∑ s ∈ T, c s p * tilted B c l (T.erase s) ξ + l p * tilted B c l T ξ) +
        (-1) * (row B p ξ * tilted B c l T ξ)) (ξ p) := by
  have h := (Predict.hasDerivAt_tilted c l T p ξ).fun_mul (hasDerivAt_damp hB p ξ)
  refine h.congr_deriv ?_
  simp only [update_eq_self, tilted, add_mul, sum_mul, mul_assoc]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end
