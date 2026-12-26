module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Cover
import Mathlib.Tactic

/-! Traversing the double cover by Q reads each bond on the twisted prism exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large.Fold (sum_half)

def flatten (P : Type) (L : ℕ+) : (Fin (2*L.val) → Row P L) ≃ (Box L → P) :=
  (Equiv.curry (Fin (2*L.val)) (Square L) P).symm.trans
    ((cover L).symm.arrowCongr (Equiv.refl P))

theorem flatten_apply (s : Fin (2*L.val) → Row P L) (u : Box L) :
    flatten P L s u = s (cover L u).1 (cover L u).2 := rfl

theorem flatten_weight (w : P → ℝ) (s : Fin (2*L.val) → Row P L) :
    (∏ u, w (flatten P L s u) ^ 2) = ∏ j, weight w (s j)^2 := by
  have h := (cover L).prod_comp (fun p => w (s p.1 p.2) ^ 2)
  conv_rhs at h => rw [Fintype.prod_prod_type]
  simpa only [flatten_apply, weight_square] using h

theorem flatten_energy (x : P → Spin N) (s : Fin (2*L.val) → Row P L) :
    energy (L.val : Long L) (x ∘ flatten P L s) =
      ∑ j, (bridge x (s j) (s (j+1)) + rung x (s j)) := by
  let E := fun p : Fin (2*L.val) × Square L =>
    ⟪(x (s p.1 p.2)).val, (x (s (p.1+1) (p.2 + delta L 1))).val⟫_ℝ +
    ⟪(x (s p.1 p.2)).val, (x (s (p.1+1) p.2)).val⟫_ℝ +
    ⟪(x (s p.1 p.2)).val, (x (s p.1 (p.2 + Pi.single 1 1))).val⟫_ℝ
  calc
    _ = ∑ u, E (cover L u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Function.comp_apply, flatten_apply, cover_time, cover_side, cover_last, E]
    _ = ∑ p, E p := (cover L).sum_comp E
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bridge, rung, ← Finset.sum_add_distrib]

theorem flatten_product (β : ℝ) (x : P → Spin N) (w : P → ℝ) (s : Fin (2*L.val) → Row P L) :
    (∏ j, Q L β x w (s j) (s (j+1))) =
      (∏ u, w (flatten P L s u) ^ 2) *
      Real.exp (β * energy (L.val : Long L) (x ∘ flatten P L s)) := by
  rw [flatten_energy, flatten_weight]
  simp only [Q, Matrix.of_apply, combine_weights (fun j => weight w (s j)),
    ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_half (fun j => rung x (s j)), add_comm]

variable [Fintype P] [DecidableEq P]

theorem Q_double (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    Q L β x w ^ (2*L.val) = D L β x w ^ L.val := by
  rw [Q_even, shift_pow, ZMod.natCast_self, shift_zero, mul_one]

theorem D_double (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    (D L β x w ^ L.val).trace = sumBox β x w (L.val : Long L) := by
  rw [← Q_double, trace_power, sumBox]
  exact Fintype.sum_equiv (flatten P L) _ _ (flatten_product β x w)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
