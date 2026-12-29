module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Future
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only a factor-four enlargement is needed to pay for the entire
sector. The discounted majorant at the initial radius includes this
enlargement at a fixed price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner
open Loop.Variation.Wedge Loop.Reverse.Bootstrap

variable {S : Finset Sweep.Site → ℝ} {M K : ℝ} {f : ℝ → ℝ}

theorem power (hs : StripEntropy S M) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) (hf : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r)
    (hv : ∀ r > (0:ℝ), budget S r ≤ f r)
    (hF : ∀ r > (0:ℝ), ∀ H > 0, r * (stripGap S r + Force.F S r H (r/4)) ≤ f r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A > (0:ℝ), Control S A (C*(1 + future f A)) := by
  refine ⟨100,by norm_num,fun A hA => ?_⟩
  have ha := hf.le hA
  have h₀ := hL A hA
  have h₁ := hv A hA
  have h₄ : 0 < 4*A := by positivity
  constructor
  · have := h₀.trans ha
    positivity
  · have hp : 0 < A/4 := by positivity
    have ht := budget_tail hs he hk hh hp
    have hu := budget_mono hs he hk hh hp hA (div_le_self hA.le (by norm_num))
    linarith only [ht,hu,h₁,ha,h₀]
  · intro b hb H hH
    have hp := sqrt_pos.mpr hb.1
    have hi := annulus hs he hk hh hA hb
    have hl := hF A hA H hH
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [hl,h₀,h₁,ha]
  intro b hb
  obtain ⟨hi,hu⟩ := sector hA hb (hL (4*A) h₄)
  refine ⟨fun r => f (4*A) * r⁻¹,?_,hi,hu.trans ?_⟩
  · intro r hr H hH
    have hp := (mul_pos hb.1 hA).trans_le hr.1
    dsimp only
    rw [← div_eq_mul_inv,le_div_iff₀' hp]
    exact (hF r hp H hH).trans (hm hp h₄ hr.2)
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  have hi := hf.entry hA 2
  rw [show A*2^(2:ℕ) = 4*A by ring] at hi
  linarith only [hi,h₀,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee
end
