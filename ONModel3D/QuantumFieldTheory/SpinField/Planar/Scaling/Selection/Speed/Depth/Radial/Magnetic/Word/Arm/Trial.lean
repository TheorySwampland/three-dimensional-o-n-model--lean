module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Rate
import Mathlib.Tactic.Linarith

/-! A comparison with a bounded perturbed tree pays the complete
graph price. The first admissible depth is independent of the final
positive growth allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Filter Network Meet.Weight WordJet PowerSeries
open Finset Real

variable {κ : Type*} {F : Flow.Frame κ} {H c ε K : ℝ} {k j : ℕ}
    {t : F.Tone} {v : Direction}

namespace Rate

/-- Compare the desired reading with one built using bounded leaves
and bounded relative perturbations of the ordinary kernels. -/
def Trial (a : Rate) (F : Flow.Frame κ) (k j : ℕ) (t : F.Tone) (ε c H : ℝ)
    (v : Direction) : Prop :=
  ∃ u : Direction, |coeff k v - coeff k u| ≤ exp (H * F.size t - c*j) ∧
    ∃ η ≥ (0:ℝ), η ≤ exp (-c * j) ∧
      Nonempty (Split F.protect F.ratio.val (Flow.draw (Flow.kinds t.val.val) t.val.val.2)
        a.q a.r a.T a.C a.D η (testNorm k (test ε k j) u))

variable {a : Rate}

theorem Trial.bound (h : Trial a F k j t ε c H v) (hc : 0 < c) (hε : 0 < ε)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hh : exp (H * F.size t - c*j) ≤ exp (-(c/2)*j) * a.price F t)
    (he : exp (-c*j) ≤ a.θ ^ Flow.count t.val.val.2) :
    |coeff k v| ≤ (a.T+a.T+1) * exp (ε*j) * a.price F t := by
  obtain ⟨u,hu,η,hη,hη',⟨hs⟩⟩ := h
  have hp : 0 ≤ a.price F t := (price_pos a.factor a.pos t).le
  have h₁ := (extract u hε k j).trans
    (mul_le_mul_of_nonneg_left (a.estimate hA hB hη (hη'.trans he) hs) (exp_pos _).le)
  have h₂ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (show -(c/2) ≤ ε from
      (neg_nonpos.mpr (half_pos hc).le).trans hε.le) (Nat.cast_nonneg j))) hp
  have h₃ : |coeff k v| ≤ |coeff k v - coeff k u| + |coeff k u| :=
    (congrArg abs (sub_add_cancel (coeff k v) (coeff k u))).symm.trans_le (abs_add_le _ _)
  linarith only [h₁,h₂,h₃,hh,hu]

theorem long (a : Rate) (F : Flow.Frame κ)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val) (hc : 0 < c) (H : ℝ) :
    ∃ D ≥ (1:ℝ), ∀ (k : ℕ) (t : F.Tone) (j : ℕ), Meet.Weight.start D (F.size t) ≤ j →
      ∀ ε > (0:ℝ), ∀ v, Trial a F k j t ε c H v →
        |coeff k v| ≤ (a.T+a.T+1) * exp (ε*j) * a.price F t := by
  obtain ⟨D,hD,h₁⟩ := Arm.allowance F a.factor a.pos hc H
  obtain ⟨E,_,h₂⟩ := Arm.reserve F a.θ_pos hc
  refine ⟨max D E,hD.trans (le_max_left _ _),fun k t j hj ε hε v h => ?_⟩
  exact h.bound hc hε hA hB
    (h₁ t j ((Layer.later (F.size_nonneg t) (le_max_left _ _)).trans hj))
    (h₂ t j ((Layer.later (F.size_nonneg t) (le_max_right _ _)).trans hj))

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
