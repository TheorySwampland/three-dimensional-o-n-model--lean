module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Truncate the entire input at once, including its constant term, and bound the discarded second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Real (exp)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {Q : Model Ω} {p : Law Ω} {F O : Ω → Direction}
    {A B D H M δ ε σ : ℝ} {k j r n : ℕ}

def cut (k : ℕ) (H : ℝ) (v : Direction) := if testNorm k 1 v ≤ H then v else 0

theorem cap (hH : 0 ≤ H) (v : Direction) : testNorm k 1 (cut k H v) ≤ H := by
  unfold cut
  split
  · assumption
  rwa [map_zero]

theorem point (hH : 0 < H) (v : Direction) :
    |testNorm k 1 (v - cut k H v)|^2 ≤ H⁻¹^r * |testNorm k 1 v|^(r+2) := by
  have hp := apply_nonneg (testNorm k 1) v
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg hp,cut]
  split
  · rw [sub_self,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rename_i he
  have h₁ : 1 ≤ H⁻¹*testNorm k 1 v :=
    (le_inv_mul_iff₀ hH).mpr (by rw [mul_one]; exact le_of_not_ge he)
  rw [sub_zero,pow_add,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₁)

theorem cut_error (hH : 0 < H) (hB : 0 ≤ B)
    (h : BoundedJet p k (r+2) D F) (he : H⁻¹^r * D^(r+2) ≤ B^2) :
    BoundedJet p k 2 B (F - cut k H ∘ F) := by
  refine ⟨hB,?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.bound
    (show 0 ≤ H⁻¹^r by positivity)).trans he)
  rw [Law.mean,Law.mean,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (H⁻¹^r)]
  exact mul_le_mul_of_nonneg_left (point hH _) (p.positive _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
