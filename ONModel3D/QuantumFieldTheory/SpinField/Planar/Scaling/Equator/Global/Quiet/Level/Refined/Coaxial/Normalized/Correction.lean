module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Payment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Divide the residual by its factor. The resulting radial
bound has the prescribed constant at each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

variable {α γ : ℝ}
variable {f f' : Space → ℝ → ℝ}

def fee (E : ℝ) := 2 * (2*E+(2*E)^2*(4*E)) * amount E

theorem fee_pos (hE : 1 ≤ E) : 0 < fee E := by
  have := zero_lt_one.trans_le hE
  unfold fee amount
  positivity

theorem corrected (hE : 1 ≤ E) (ha : 0 < a) (he : fee E * ε ≤ η)
    (hk : Tight (4*E) k) (hp : ∀ r ∈ widths, 1/(2*E) ≤ k r)
    (hs : Tight (amount E * ε * errorSize a x) l) :
    Tight (η*errorSize a x) (fun r => (k r)⁻¹*l r) := by
  have := zero_lt_one.trans_le hE
  refine enlarge (times (reciprocal (by positivity : 0 < 2*E) hk hp) hs) ?_
  exact le_trans (le_of_eq (show _ = fee E * ε * errorSize a x by unfold fee; ring))
    (mul_le_mul_of_nonneg_right he ((sq_nonneg a).trans (size_lower ha x)))

theorem scales (hE : 1 ≤ E) (hη : 0 < η) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) ε₀, 16000*E^2*ε ≤ 1/(2*E) ∧ fee E*ε ≤ η := by
  have := zero_lt_one.trans_le hE
  have hp := fee_pos hE
  refine ⟨min (1/(2*E)/(16000*E^2)) (η / fee E),by positivity,fun ε hε => ?_⟩
  rw [mul_comm (16000*E^2),mul_comm (fee E)]
  exact ⟨(le_div_iff₀ (by positivity)).mp (hε.2.trans (min_le_left _ _)),
    (le_div_iff₀ hp).mp (hε.2.trans (min_le_right _ _))⟩

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
