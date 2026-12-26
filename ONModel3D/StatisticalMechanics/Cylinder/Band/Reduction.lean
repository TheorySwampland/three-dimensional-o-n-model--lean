module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Choice
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Order
import Mathlib.Tactic

/-! Both batches reduce to a single diagonal direction with controlled
loss, positions and total retained difference order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory
open Slab (Label Near double)
open Cyclic (delta)

variable {N L : ℕ+}

theorem card_label (a : ℕ) : Fintype.card (Label a) = 4*a := by
  simp [Label]
  omega

theorem reduction (μ : Measure (Cube L → Spin N)) [IsFiniteMeasure μ]
    (i : Fin N) (k d a : ℕ) :
    ∃ (rev : Bool) (s : Label a → Cube L) (K : Label a → ℕ),
      Near rev k d s ∧ (∀ p, K p ≤ k) ∧ 2*a*k ≤ ∑ p, K p ∧
      |∫ σ, double i k d a σ ∂μ| ≤
        4^(4*a*k) * |∫ σ, ∏ p, delta rev (s p) (K p) i σ ∂μ| := by
  let x (p : Label a) := origin L d p.1 p.2.val
  obtain ⟨rev,j,u,hj,hu⟩ := choose μ i k x
  refine ⟨rev,fun p => place rev (x p) k (j p) (u p).val,fun p => keep rev k (j p),
    fun p => place_level _ _ _ _ _ _ _ _,fun _ => keep_le _ _ _,?_,?_⟩
  · rw [card_label,show 4*a*k = 2*(2*a*k) by ring] at hj
    exact Nat.le_of_mul_le_mul_left hj (by decide)
  rw [card_label] at hu
  simp_rw [double_eq]
  exact hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
