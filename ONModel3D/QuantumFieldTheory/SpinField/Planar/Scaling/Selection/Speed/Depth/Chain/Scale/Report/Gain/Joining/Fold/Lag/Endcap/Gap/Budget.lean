module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Advance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common multiplier bounds the next report, its exterior comparison error and its discounted free first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Real Finset WordJet TreeJet
open scoped Classical Topology

variable {M D θ K η E W r : ℝ} {k i : ℕ}

def budget (M D : ℝ) (k : ℕ) := 6 + rate M D + loss k

theorem budget_base (hM : 1 ≤ M) (hD : 0 ≤ D) (k : ℕ) : 6 ≤ budget M D k := by
  have hr := rate_nonneg hM hD
  have hl : 0 ≤ loss k := by unfold loss; positivity
  unfold budget
  linarith only [hr,hl]

theorem allowance (hM : 1 ≤ M) (hD : 0 ≤ D) (k i : ℕ) (hK : 0 ≤ K)
    (he : 0 ≤ η) (E : ℝ) :
    6*(budget M D k^i*K) ≤ budget M D k^(i+1)*K ∧
    E+η*(budget M D k^i*K) + η*(2*(budget M D k^i*K)) ≤ E+η*(budget M D k^(i+1)*K) := by
  let B := budget M D k
  have hb : 6 ≤ B := budget_base hM hD k
  have hp : 0 ≤ B := by linarith only [hb]
  have h : 6*(B^i*K) ≤ B^(i+1)*K := by
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  refine ⟨h,?_⟩
  have hl : 3*(B^i*K) ≤ B^(i+1)*K :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 6) (by positivity)) h
  linarith only [mul_le_mul_of_nonneg_left hl he]

theorem fee (hM : 1 ≤ M) (hD : 0 ≤ D) (k i : ℕ) (hK : 0 ≤ K)
    (he : 0 ≤ η) (hw : 0 ≤ W) (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    rate M D*θ * (budget M D k^i * (θ^i*W+η*K)) +
        loss k*(η*(budget M D k^i*K)) ≤
      budget M D k^(i+1) * (θ^(i+1)*W+η*K) := by
  have hr := rate_nonneg hM hD
  have hl : 0 ≤ loss k := by unfold loss; positivity
  let B := budget M D k
  have hb : rate M D + loss k ≤ B := by unfold B budget; linarith only [hr,hl]
  have hp : 0 ≤ B := (add_nonneg hr hl).trans hb
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ rate M D * B^i * η * K by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right hl).trans hb) (show 0 ≤ B^i*(θ^(i+1)*W) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ B^i*η*K by positivity)
  rw [pow_succ θ] at h₂
  rw [pow_succ θ,pow_succ (budget M D k)]
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
