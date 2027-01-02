module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Payment
import Mathlib.Tactic.Positivity

/-! In each coefficient the moving part is a finite convolution, but the vacuum uses only the current coefficient. A uniform bound on the multiplier and a single extra power suffice for both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Resolve
open scoped Topology Classical

variable {X D V E I G U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


open Finset

variable {k i : ℕ} {A ε ρ : ℝ} {Z : ℕ → I} {f g : ℕ → E}

def priceOf (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V) (k : ℕ) (A : ℝ) :=
  ((k:ℝ)+1)*(‖L‖*A) + ‖M‖

theorem difference (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V)
    (hi : i ≤ k) (he : 0 ≤ ε) (ha : 0 ≤ A) (hr : |ρ| ≤ 1)
    (hz : ∀ m ≤ i, ‖Z m‖ ≤ A) (hu : ∀ m ≤ i, ‖f m - g m‖ ≤ ε) :
    ‖((∑ m ∈ range (i+1), L (Z m) (f (i-m))) + ρ • M (f i)) -
      ((∑ m ∈ range (i+1), L (Z m) (g (i-m))) + ρ • M (g i))‖ ≤ priceOf L M k A * ε := by
  rw [add_sub_add_comm,← sum_sub_distrib,← smul_sub,← map_sub,priceOf,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hh (m : ℕ) (hm : m ∈ range (i+1)) :
        ‖L (Z m) (f (i-m)) - L (Z m) (g (i-m))‖ ≤ ‖L‖ * A * ε := by
      rw [← map_sub]
      exact (L.le_opNorm₂ ..).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hz m (mem_range_succ_iff.mp hm)) (norm_nonneg L))
          (hu _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity))
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hi) le_rfl)
        (by positivity)) he
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu i le_rfl) (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
