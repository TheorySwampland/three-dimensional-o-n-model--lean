module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Select the amplification before shrinking the perturbation.
All sizes allowed by a single ancestor budget use the same radius,
including singleton requests at the edge of the price layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Initial

open Real (exp)
open Filter
open scoped Topology

structure Margin (D : ℕ) (F B γ y r : ℝ) : Prop where
  factor : 0 ≤ F
  bound : 0 ≤ B
  positive : 1 ≤ y
  radius : 0 ≤ r
  later : y*r ≤ 1
  initial : multiplier*(y*r) ≤ 1
  exponential : exp (2*(multiplier*(y*r))*D) ≤ 2
  slope : (initialRate (y*r) D + y*r + r)*F ≤ 1/2
  total : 9*B/y + 2*B*r*F ≤ γ

variable {D : ℕ} {F B γ y r : ℝ}

theorem margin (D : ℕ) (hF : 0 ≤ F) (hB : 0 ≤ B) (hg : 0 < γ) :
    ∃ y : ℝ, 1 ≤ y ∧ ∀ᶠ r in 𝓝 (0:ℝ), 0 ≤ r → Margin D F B γ y r := by
  let y := 9*B/γ+1
  have hy : 1 ≤ y := by unfold y; exact le_add_of_nonneg_left (by positivity)
  have hl : 9*B/y < γ := (div_lt_iff₀ (zero_lt_one.trans_le hy)).mpr
    ((div_lt_iff₀' hg).mp (lt_add_of_pos_right _ zero_lt_one))
  have h₁ : Tendsto (fun r : ℝ => y*r) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul y
  have h₂ := h₁.const_mul multiplier
  have h₃ := (h₂.const_mul 2).mul_const (D:ℝ)
  have h₄ := (((h₂.add h₃).add h₁).add (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const F
  have h₅ := (((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul (2*B)).mul_const F).const_add (9*B/y)
  refine ⟨y,hy,?_⟩
  filter_upwards [h₁.eventually_le_const zero_lt_one,
    h₂.eventually_le_const (show _ < (1:ℝ) by simp),h₃.rexp.eventually_le_const (show _ < (2:ℝ) by norm_num),
    h₄.eventually_le_const (show _ < (1/2:ℝ) by norm_num),h₅.eventually_le_const (show _ < γ by simpa using hl)]
    with r h₁ h₂ h₃ h₄ h₅
  exact fun hr => ⟨hF,hB,hy,hr,h₁,h₂,h₃,h₄,h₅⟩

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
