module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Carry the measured leg, its exact constant term and its paid marginal difference to the shrinking disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {k n : ℕ} {r δ η M H ε : ℝ} {v f : J → Direction} {X : I → Direction}

open Real (exp)
variable {U : Set Site} {u : I → Direction} {j : ℕ}

local notation "ρ" => Arm.test ε k j

theorem scale (hε : 0 < ε) (h : Positive.Leg Q T P U k 1 M η u f) :
    Positive.Leg Q T P U k ρ M (η*exp (ε*j)) u f := by
  have hp (z) := norm_scale (Real.exp_pos _).le (TreeJet.test_le hε k j) k z
  obtain ⟨v,hv,ht,ha⟩ := h.replacement
  refine ⟨fun i => (hp _).trans (h.price i),fun i => (hp _).trans (h.bound i),h.zero,
    v,restore hε hv,fun i => (hp _).trans (ht i),?_⟩
  refine le_trans ?_ (ha.trans (le_mul_of_one_le_right hv.nonneg
    (Real.one_le_exp_iff.mpr (by positivity))))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp _) (Q.charge_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
