module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Prism
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Inequality
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Heat
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Ring
import Mathlib.Tactic

/-! The ordinary-grid kernel counts the physical prism with any periodic time length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large (prismMap)

def partition [Fintype P] (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (n : ℕ)
    [NeZero n] : ℝ :=
  ∑ σ : Periodic.T n L → P, (∏ u, (w (σ u))^2) *
    torusWeight β (prismMap n L.val) (x ∘ σ)

theorem T_transpose (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    (T L β x w)ᵀ = T L β x w := by
  ext s t
  simp only [T, Matrix.transpose_apply, Matrix.of_apply, Vacuum.kernel_symm β (x ∘ s) (x ∘ t),
    mul_comm (weight w t) (weight w s)]

variable {n : ℕ} [NeZero n]

def ordinary (P : Type) (n : ℕ) [NeZero n] (L : ℕ+) :
    (Periodic.T n L → P) ≃ (Fin n → Row P L) :=
  ((((ZMod.finEquiv n).toEquiv.prodCongr (finTwoArrowEquiv (ZMod L.val))).symm).arrowCongr
    (Equiv.refl P)).trans (Equiv.curry _ _ _)

theorem ordinary_weight (w : P → ℝ) (σ : Periodic.T n L → P) :
    (∏ u, (w (σ u))^2) = ∏ j, weight w (ordinary P n L σ j)^2 := by
  rw [← ((ZMod.finEquiv n).toEquiv.prodCongr (finTwoArrowEquiv (ZMod L.val))).prod_comp,
    Fintype.prod_prod_type]
  simp only [weight_square]
  rfl

theorem ordinary_kernel (β : ℝ) (x : P → Spin N) (σ : Periodic.T n L → P) :
    torusWeight β (prismMap n L.val) (x ∘ σ) =
      ∏ j, kernel β (x ∘ ordinary P n L σ j) (x ∘ ordinary P n L σ (j+1)) := by
  rw [Periodic.weight]
  symm
  refine Fintype.prod_equiv (ZMod.finEquiv n).toEquiv _ _ fun j => ?_
  have he := FixedCenter.Large.Fold.finEquiv_add_one n j
  change kernel β (Periodic.layers (x ∘ σ) (ZMod.finEquiv n j))
    (Periodic.layers (x ∘ σ) (ZMod.finEquiv n (j+1))) = _
  rw [he]
  rfl

theorem ordinary_product (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (σ : Periodic.T n L → P) :
    (∏ u, w (σ u)^2) * torusWeight β (prismMap n L.val) (x ∘ σ) =
      ∏ j, T L β x w (ordinary P n L σ j) (ordinary P n L σ (j+1)) := by
  rw [ordinary_weight w σ, ordinary_kernel]
  simp only [T, Matrix.of_apply, combine_weights (fun j => weight w (ordinary P n L σ j))]

variable [Fintype P] [DecidableEq P]

theorem trace_T (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (n : ℕ) [NeZero n] :
    (T L β x w ^ n).trace = partition L β x w n := by
  rw [trace_power, partition]
  symm
  exact Fintype.sum_equiv (ordinary P n L) _ _ (ordinary_product β x w)

theorem trace_total (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    (T L β x w ^ L.val).trace = total (L := L) β x w (fun _ => 1) := by
  rw [trace_T, partition, total]
  simp only [mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
