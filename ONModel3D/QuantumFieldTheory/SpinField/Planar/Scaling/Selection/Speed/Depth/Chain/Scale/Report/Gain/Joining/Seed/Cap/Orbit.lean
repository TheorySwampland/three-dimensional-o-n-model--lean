module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Withdraw the scalar factors of both copies from the exact
pressure trajectory. Both contact rounds are counted on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Real (exp)
open Translation.Attach (sumRate sumRate_le)
open Spherical.Pressure (Tower)
open Reference.Tuning (partition)

def allowance (K : ℕ) (u : ℝ) (j m : ℕ) := 4*sumRate K u j m

theorem allowance_le {K : ℕ} {u : ℝ} (hu : 0 ≤ u) (hs : 8*K*u ≤ 1) (j m : ℕ) :
    allowance K u j m ≤ 1 := by
  have h : sumRate K u j m ≤ sumRate K u 0 m :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le _))
      fun _ _ _ => by positivity
  unfold allowance
  linarith only [h,sumRate_le hu K m,hs]

theorem allowance_next (K : ℕ) (u : ℝ) {j m : ℕ} (hj : j < m) :
    let x := K*(u*(1/2)^j)
    allowance K u j m = x+(x+(x+(x+allowance K u (j+1) m))) := by
  dsimp only [allowance,sumRate]
  rw [sum_eq_sum_Ico_succ_bot hj]
  ring

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {m : ℕ} {r C L : ℝ}

theorem paired (w : Tower V m r C L) (x : ∀ i, V i) (hx : ∀ i < m, x (i+1) = w.T i (x i))
    (hs : ∀ i ≤ m, ‖x i‖ ≤ r+r) {K n : ℕ} {B u G : ℝ}
    (hB : 0 ≤ B) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (h : Debit B n (allowance K u 0 m) 1 (partition m w.count w.P x ^ 2) (G:ℂ)) :
    G ≤ B*exp n * w.Z 0 (x 0)^2 := by
  rw [w.product x hx hs]
  have he := h.bound hB
  rw [Complex.norm_real,Real.norm_eq_abs,mul_one,mul_right_comm] at he
  refine (le_abs_self G).trans (he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB) (sq_nonneg _)))
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (allowance_le hu hk _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
