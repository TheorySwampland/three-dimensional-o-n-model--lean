module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform error in the lower row costs a geometric sum over retained arms. The original decay keeps this cost independent of their count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Finset PowerSeries WordJet Relay.Era
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    {S : Relay.System Ω κ} {O X : Ω → Direction} {B R ρ A δ : ℝ} {m n k : ℕ}

theorem sum_arms {f : ℕ → κ → ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (hA : 0 ≤ A)
    (hf : ∀ i < m, ∀ c, |f i c| ≤ A * ρ^(i+1)) :
    |∑ i ∈ range m, ∑ c, f i c| ≤ Fintype.card κ * (A * (1-ρ)⁻¹) := by
  rw [← sum_range_reflect (fun i => ∑ c, f i c) m]
  have h := Lag.across (n := m) (η := 0) (f := fun i => f (m-1-i)) hρ hr hA (by
    intro i hi c
    rw [add_zero,show m-i = m-1-i+1 by omega]
    exact hf _ (by omega) _)
  simpa only [mul_zero,add_zero] using h

theorem replace {U V : ℕ → κ → ℕ → ℝ}
    (hm : m ≤ n) (hρ : 0 ≤ ρ) (hr : ρ < 1) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (h : Relay.Era.Estimate S B R O X n k ρ A)
    (he : ∀ i < m, ∀ c q, q ≤ k → |U (i+1) c q - V (i+1) c q| ≤ δ) :
    |recent (arm S B O n) U m k - recent (arm S B O n) V m k| ≤
      charge κ k ρ * A * δ := by
  unfold recent
  simp only [← sum_sub_distrib,← mul_sub]
  have hp : 0 ≤ A*δ := mul_nonneg hA hδ
  have hu (q : ℕ) (hq : q ∈ range (k+1)) (i : ℕ) (hi : i < m) (c : κ) :
      |arm S B O n i c q * (U (i+1) c (k-q) - V (i+1) c (k-q))| ≤ A*δ*ρ^(i+1) := by
    have ht := h.term (n-(i+1)) (by omega) c q (mem_range_succ_iff.mp hq)
    rw [Nat.sub_sub_self (show i+1 ≤ n by omega)] at ht
    rw [abs_mul,mul_right_comm A]
    exact mul_le_mul ht (he i hi c _ (Nat.sub_le ..)) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq =>
    sum_arms hρ hr hp (hu q hq)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one,charge]
  exact le_trans (le_add_of_nonneg_left hp) (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
