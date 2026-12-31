module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the same atom bound along a decaying background, uniformly
for complex readings dominated by the centered and scalar costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

theorem decay (h : Local G S U N d B a) (hr : Set.InjOn rank ↑S)
    {W : I → ℝ} {C δ β ρ : ℝ} {j : ℕ}
    (hc : ∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i : ℝ)) ≤ C * ρ^j)
    (hb : B ≤ β * ρ^j) (hδ : C + 4*β ≤ δ) (hρ : 0 ≤ ρ)
    {w : Atom I → ℂ} (hw : ∀ i ∈ atoms G S, ‖w i‖ ≤ weight G rank a W i) (x : X) :
    ∑ i ∈ atoms G S with x ∈ region U i, ‖w i‖ * exp (2*(degree d i:ℝ)) ≤ δ * ρ^j := by
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (hw i (mem_filter.mp hi).1) (Real.exp_pos _).le).trans ((charge h hr hc x).trans ?_)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hδ (pow_nonneg hρ _)

theorem quarter (h : Local G S U N d B a) (hr : Set.InjOn rank ↑S)
    {W : I → ℝ} {C δ β ρ : ℝ} {j : ℕ}
    (hc : ∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i : ℝ)) ≤ C * ρ^j)
    (hb : B ≤ β * ρ^j) (hδ : C + 4*β ≤ δ) (hδ₀ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 1/4) {w : Atom I → ℂ}
    (hw : ∀ i ∈ atoms G S, ‖w i‖ ≤ weight G rank a W i) (x : X) :
    ∑ i ∈ atoms G S with x ∈ region U i, ‖w i‖ * exp (2*(degree d i:ℝ)) ≤ δ * (1/4)^j :=
  (decay h hr hc hb hδ hρ hw x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρ' _) hδ₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
