module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Diagonal
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Wide
import Mathlib.Tactic

/-! Removing the optional translation of the long period by an even-length trace comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large.Fold (sum_half)

theorem wide_grid (d : Long L) (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (s : Fin L.val → Wide P L) :
    (∏ j, W L β x w (s j) (partner d s j)) =
      (∏ j, wt w (s j)^2) *
        Real.exp (β * ∑ j, (flat x (s j) + side x (s j) (partner d s j))) := by
  simp only [W, Matrix.of_apply, partner_wt, partner_flat, combine_weights (fun j => wt w (s j)),
    ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_half (fun j => flat x (s j))]

theorem wide_weight (d : Long L) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (σ : Box L → P) :
    (∏ u, w (σ u)^2) * Real.exp (β * energy d (x ∘ σ)) =
      ∏ j, W L β x w (wideRows P L σ j) (partner d (wideRows P L σ) j) := by
  rw [wide_energy, wide_grid, ← (wideChart L).prod_comp, Fintype.prod_prod_type]
  simp only [wt, ← Finset.prod_pow]
  rfl

variable [Fintype P] [DecidableEq P]

theorem sumBox_eq (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (d : Long L) :
    sumBox β x w d = ∑ s, (W L β x w ^ L.val) s (twist P d s) := by
  rw [power_seam]
  exact Fintype.sum_equiv (wideRows P L) _ _ (wide_weight d β x w)

theorem sumBox_le (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (d : Long L)
    (hL : Even L.val) : sumBox β x w d ≤ sumBox (L := L) β x w 0 := by
  rw [sumBox_eq, sumBox_eq]
  have h : twist P (L := L) 0 = Equiv.refl (Wide P L) := by
    ext s z
    rw [twist_apply, show ((0, 0) : Plane L) = 0 from rfl, add_zero]
    rfl
  rw [h]
  exact even_seam_le _ (W_transpose L β x w) _ hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
