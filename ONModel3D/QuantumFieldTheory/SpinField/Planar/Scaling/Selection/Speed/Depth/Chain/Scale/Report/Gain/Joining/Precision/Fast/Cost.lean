module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Schedule
import Mathlib.Tactic.Positivity

/-! Translating the starting depth charges the rate only once.
The remaining budget is summable over all subsequent depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset Real
open scoped Classical

variable {D : ℕ → ℝ} {b δ F : ℝ} {M : ℕ}

def Priced (D : ℕ → ℝ) (b : ℝ) (M : ℕ) (δ : ℝ) :=
  ∀ i : ℕ, D i ≤ δ * ((b^M)⁻¹)^i

theorem Priced.mono (h : Priced D b M F) (hf : F ≤ δ) (hb : 0 < b) :
    Priced D b M δ :=
  fun i => (h i).trans (mul_le_mul_of_nonneg_right hf (by positivity))

theorem Priced.tail (h : Priced D b M δ) (hb : 2 ≤ b) (hm : 0 < M)
    (hd : 0 ≤ δ) (hF : 0 ≤ F) (i j : ℕ) :
    F * D (i+j) ≤ schedule (F*δ) (((b^M)⁻¹)^i) j := by
  have hb' : 1 ≤ b := one_le_two.trans hb
  have hp : 0 < b := zero_lt_one.trans_le hb'
  have hr : (b^M)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two (hb.trans (le_self_pow₀ hb' hm.ne'))
  refine (mul_le_mul_of_nonneg_left (h (i+j)) hF).trans ?_
  rw [pow_add,schedule,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr j) (by positivity)

theorem Priced.mesh {X I : Type} {U : I → Finset X} {S : Finset I}
    {m : I → ℕ} {w : I → ℝ}
    (h : Priced D b M δ) (hb : 2 ≤ b) (hm : 0 < M)
    (hd : 0 ≤ δ) (hF : 0 ≤ F) (i j : ℕ)
    (hw : ∀ x, ∑ a ∈ S with x ∈ U a, w a * exp (2*(m a:ℝ)) ≤ F * D (i+j)) :
    ∀ x, ∑ a ∈ S with x ∈ U a, w a * exp (2*(m a:ℝ)) ≤
      schedule (F*δ) (((b^M)⁻¹)^i) j :=
  fun x => (hw x).trans (h.tail hb hm hd hF i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
