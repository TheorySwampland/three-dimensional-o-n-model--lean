module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ring
import Mathlib.Tactic

/-! Both square roots of a grid mass combine at their common layer, including at the translated seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

theorem combine_weights {n : ℕ} [NeZero n] (W H : Fin n → ℝ) :
    (∏ j, W j * W (j + 1) * H j) = (∏ j, W j ^ 2) * ∏ j, H j := by
  have he : (∏ j, W (j + 1)) = ∏ j, W j := Equiv.prod_comp (Equiv.addRight 1) W
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, he, Finset.prod_pow, sq]

theorem weight_square (w : P → ℝ) (s : Row P L) :
    weight w s ^ 2 = ∏ z, w (s z) ^ 2 := by rw [weight, Finset.prod_pow]

theorem Q_seam (β : ℝ) (x : P → Spin N) (w : P → ℝ) {p : ℕ} [NeZero (2*p)]
    (σ : Fin (2*p) → Row P L) (j : Fin (2*p)) :
    Q L β x w (σ j) (if j.val+1 = 2*p then slide (p : ZMod L.val) (σ (j+1)) else σ (j+1)) =
      weight w (σ j) * weight w (σ (j+1)) *
      halfKernel β (x ∘ σ j)
        (if j.val+1 = 2*p then slide (p : ZMod L.val) (x ∘ σ (j+1)) else x ∘ σ (j+1)) := by
  split <;> simp only [Q_eq, weight_slide]; rfl

variable [Fintype P] [DecidableEq P]

theorem trace_D (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (p : ℕ) [NeZero (2*p)] :
    (D L β x w ^ p).trace = ∑ σ : Fin (2*p) → Row P L,
      (∏ j, ∏ u, (w (σ j u))^2) * skew L β p (fun j u => x (σ j u)) := by
  rw [D_power, Matrix.trace]
  simp only [Matrix.diag_apply, mul_shift, neg_neg]
  rw [power_seam]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Q_seam, combine_weights (fun j => weight w (σ j)), weight_square]
  rfl

theorem trace_D_flat (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (p : ℕ) [NeZero (2*p)] :
    (D L β x w ^ p).trace = ∑ σ : Fin (2*p) × Square L → P,
      (∏ u, (w (σ u))^2) * skew L β p (fun j u => x (σ (j,u))) := by
  rw [trace_D]
  symm
  refine Fintype.sum_equiv (Equiv.curry (Fin (2*p)) (Square L) P) _ _ fun σ => ?_
  rw [Fintype.prod_prod_type]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
