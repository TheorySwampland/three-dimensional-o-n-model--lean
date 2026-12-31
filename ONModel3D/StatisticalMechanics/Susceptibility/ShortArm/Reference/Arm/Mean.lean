module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Power
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic

/-! Average the cutoff inequality without changing the normalization.
The action may come from a true periodic graph or from a conditional
law with auxiliary signs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm

open LeeYang (mean)
open LayerBridge.Capacity (mean_mono mean_add mean_const mean_const_mul)

variable {I : Type} [Fintype I] {N : ℕ+} {H F : (I → Spin N) → ℝ}
    {β : ℝ} {n r P : ℕ}

theorem mean_cutoff (hβ : 0 ≤ β) (hn : 3 ≤ n) (hC : 12*β+1 ≤ (n:ℝ)) (hr : r ≤ n^8)
    (hH : Continuous H) (hF : Continuous F)
    (G : Site → (I → Spin N) → ℝ) (hG : ∀ y, Continuous (G y))
    (hcost : ∀ σ, F σ ≤ 6 * β * ((box r).card + 1 : ℝ) * cutoff n P +
      (cutoff n P ^ 2)⁻¹ * ∑ y ∈ Wire.wall r, G y σ)
    (hp : ∀ y ∈ Wire.wall r, mean H (G y) ≤ 1 / (n:ℝ)^pairPower P) :
    mean H F ≤ 1 / (n:ℝ)^P := by
  have hs : Continuous (fun σ => ∑ y ∈ Wire.wall r, G y σ) :=
    continuous_finsetSum _ fun y _ => hG y
  have ht := hs.const_mul ((cutoff n P ^ 2)⁻¹)
  refine (mean_mono hH hF (continuous_const.fun_add ht) hcost).trans ?_
  rw [mean_add H continuous_const ht hH, mean_const hH, mean_const_mul,
    FixedCenter.Large.Window.mean_sum hH _ _ hG]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp)
    (inv_nonneg.mpr (sq_nonneg _)))) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact absorb hβ hn hC hr P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm
