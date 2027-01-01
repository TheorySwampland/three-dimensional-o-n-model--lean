module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover support membership from the quantitative equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

theorem Quantified.equation (hq : Quantified E θ a η b U g Q)
    (hE : 1 ≤ E) (ht : θ ∈ belt) {X Y : ℝ → Set ℂ} (hs : Sweep C β X Y g) :
    Equation θ a η b U g Q := by
  intro c hc h hh
  obtain ⟨F,hF,k,hk⟩ := hq c hc h hh
  refine ⟨F,hF,?_⟩
  intro r hr z
  have hp := (hs.rim r hr).start
  have h₀ : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (hs.rim r hr).size.1
  have he := zero_lt_one.trans_le hE
  have h₁ : 0 < k r := lt_of_lt_of_le (by positivity) (hk r hr).1.1
  have ho := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  let o := orbit (θ,r)
  have hw : 0 < 2*o^2/(4+‖o • z‖^2) := by unfold o; positivity
  have h₂ : residual o g r c z - 2*c*h*(2*o^2/(4+‖o • z‖^2)) =
      (2*o^2/(4+‖o • z‖^2)) * (Stack.level g r z - 2*c*(Stack.ordinate g r z + h)) := by
    rw [Stack.Portal.residual,Stack.level,Stack.ordinate,dist_eq_norm]
    ring
  have sign {a : ℝ} (ha : 0 < a) (x : ℝ) : a*x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (show a*x < a*0 ↔ x < 0 from mul_lt_mul_iff_right₀ ha)
  dsimp only
  rw [Stack.mem_shifted h₀ hp,← sub_neg,← sign hw,
    ← h₂,← (hk r hr).2 z,sign h₁,sub_neg]

theorem Quantitative.stable (hq : Quantitative E η ε δ) (hE : 1 ≤ E) :
    Stable E η ε δ := by
  intro θ a u U b b₁ b₂ C β g X Y P Q t v m n ht hs hw hr ha hu hv hb hd h₁ h₂ hn hq' he
  exact (hq ht hs hw hr ha hu hv hb hd h₁ h₂ hn hq' he).equation hE ht hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
