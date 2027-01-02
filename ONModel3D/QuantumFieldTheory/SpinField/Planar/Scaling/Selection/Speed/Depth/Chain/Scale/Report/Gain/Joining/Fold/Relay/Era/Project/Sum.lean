module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Product
import Mathlib.Tactic.Ring

/-! Pay the product comparison for every retained lag at each lower degree, with one common row price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project

open Finset
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι] {m k : ℕ} {A δ G H : ℝ}
    (P : ι × κ → ℝ)

omit [Fintype ι] in
theorem expand (a : ι) (T : κ → ℕ → κ → ℕ → ℝ) (U : ℕ → κ → ℕ → ℝ)
    (m k : ℕ) :
    (∑ i, P (a,i) * recent (T i) U m k) =
      ∑ q ∈ range (k+1), ∑ l ∈ range m, ∑ i, P (a,i) * ∑ b, T i l b q * U (l+1) b (k-q) := by
  unfold recent
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem compare (a : ι) (T : κ → ℕ → κ → ℕ → ℝ) (U : ℕ → κ → ℕ → ℝ)
    (W V : ℕ → ι → ℕ → ℝ)
    (hw : ∀ l < m, ∀ c q, q ≤ k → |W l c q| ≤ H*A)
    (hp : ∀ l < m, ∀ b q, q ≤ k →
      |(∑ c, W l c q * P (c,b)) - ∑ i, P (a,i) * T i l b q| ≤ G*δ)
    (hu : ∀ r, 1 ≤ r → r ≤ m → ∀ b q, q ≤ k → |U r b q| ≤ A)
    (hv : ∀ r, 1 ≤ r → r ≤ m → ∀ c q, q ≤ k →
      |(∑ b, P (c,b) * U r b q) - V r c q| ≤ G*δ) :
    |(∑ i, P (a,i) * recent (T i) U m k) - recent W V m k| ≤
      ((k:ℝ)+1) * (m * (capacity κ ι G H * A * δ)) := by
  rw [expand,recent,← sum_sub_distrib]
  conv_rhs => rw [← Nat.cast_add_one,← nsmul_eq_mul,← card_range (k+1),← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => ?_)
  have hk := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [← sum_sub_distrib]
  conv_rhs => rw [← nsmul_eq_mul,← card_range m,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l hl => ?_)
  have hm := mem_range.mp hl
  exact product P a (fun i b => T i l b q) (fun b => U (l+1) b (k-q))
    (fun c => W l c q) (fun c => V (l+1) c (k-q))
    (fun c => hw l hm c q hk) (fun b => hp l hm b q hk)
    (fun b => hu (l+1) (Nat.succ_pos _) hm b _ (Nat.sub_le ..))
    (fun c => hv (l+1) (Nat.succ_pos _) hm c _ (Nat.sub_le ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
