module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Sum the coarse-cell replacement errors only after all children have been placed on the common arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Filter Finset WordJet PowerSeries
open Lag (Terminal observed)
open scoped Classical

variable {Ω κ I Y : Type} [Fintype Ω] [Fintype κ] [Fintype I] [Fintype Y]
    {n k j : ℕ} {ρ B R U Z δ : ℝ}
    {v v' : ℕ → κ → ℕ → ℝ} {t : Fin (n+1) → ℕ}
    {A : I → Fin (n+1) → κ → Bool → ℕ → ℝ} {y : Y → I}

theorem half_price (p q : Y → ℝ) (v : ℝ) (h : ∀ i, |p i - q i| ≤ 1/2)
    (hs : |(∑ i, p i) - Fintype.card Y * v| ≤ Fintype.card Y * (1/2:ℝ)) :
    |(∑ i, q i) - Fintype.card Y * v| ≤ Fintype.card Y * (1:ℝ) := by
  have ht : |(∑ i, q i)-(∑ i, p i)| ≤ Fintype.card Y * (1/2:ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
      (abs_sub_comm ..).trans_le (h i)).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  exact (abs_sub_le _ (∑ i, p i) _).trans ((add_le_add ht hs).trans_eq (by ring))

theorem point_price {p q v : ℝ} (h : |v-p| ≤ 1/2) (h' : |p-q| ≤ 1/2) : |v-q| ≤ 1 :=
  (abs_sub_le ..).trans ((add_le_add h h').trans_eq (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
