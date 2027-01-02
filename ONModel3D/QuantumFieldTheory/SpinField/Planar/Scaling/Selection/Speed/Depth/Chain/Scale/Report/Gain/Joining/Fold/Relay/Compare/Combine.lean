module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Sum a fixed list of priced replacements without paying the conditioning cost a second time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet Network TreeJet
open Real (exp)
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] {Q : Model Ω}
    {X O : Ω → Direction} {F G : ι → Ω → Direction} {c : ι → ℝ}
    {k n l : ℕ} {a M H E Z η δ : ℝ}

def combine (c : ι → ℝ) (F : ι → Ω → Direction) :=
  ∑ i, (fun _ => C (c i)) * F i

omit [Fintype Ω] in
theorem combine_bound (hc : ∑ i, |c i| ≤ H) (hM : 0 ≤ M)
    (hf : ∀ i x, testNorm k a (F i x) ≤ M) (x : Ω) :
    testNorm k a (combine c F x) ≤ H*M := by
  rw [combine,Finset.sum_apply]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    ((sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hc hM)))
  rw [Pi.mul_apply]
  exact (scaled ..).trans (mul_le_mul_of_nonneg_left (hf i x) (abs_nonneg _))

theorem combine_mul (c : ι → ℝ) (F : ι → Ω → Direction) (X : Ω → Direction) :
    Q.law (combine c F * X) = ∑ i, C (c i) * Q.law (F i * X) := by
  simp only [Model.law,combine,sum_mul,Finset.sum_apply,Pi.mul_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem combine_sub (hc : ∑ i, |c i| ≤ H) (he : 0 ≤ E)
    (h : ∀ i, testNorm k a (Q.law (F i * X)-Q.law (G i * X)) ≤ E) :
    testNorm k a (Q.law (combine c F * X)-Q.law (combine c G * X)) ≤ H*E := by
  rw [combine_mul,combine_mul,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    ((sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hc he)))
  rw [← mul_sub]
  exact (scaled ..).trans (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem loss_mono (hn : n ≤ l) (hM : 1 ≤ M) (hH : 0 ≤ H) (hd : 0 ≤ δ) (he : 0 ≤ η) :
    loss n M H δ η ≤ loss l M H δ η := by
  unfold loss
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
