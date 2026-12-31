module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small-set comparisons suffice for total variation: when the
number of tested sites is large, pay the two full probability masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Reference
open Meet.Taylor (table)
open Joining.Transport (Near)
open UniqueCFT.Report (Law)
open scoped Classical

variable {X : Type} [Fintype X] {p q : Law X} {δ C x η : ℝ}

theorem near_of_unit (h : ∀ f : X → ℝ, (∀ z, |f z| ≤ 1) → |p.mean f - q.mean f| ≤ δ) :
    Near p q δ := by
  intro B f hB hf
  rcases hB.eq_or_lt with he|he
  · subst B
    have hf₀ : f = fun _ => 0 := funext fun z => abs_nonpos_iff.mp (hf z)
    simp [hf₀]
  have ht := h (fun z => f z * B⁻¹) (fun z => by
    rw [abs_mul,abs_of_pos (inv_pos.mpr he),← div_eq_mul_inv,div_le_iff₀ he,one_mul]
    exact hf z)
  rw [Law.mean_mul_const,Law.mean_mul_const,← sub_mul,abs_mul,
    abs_of_pos (inv_pos.mpr he),← div_eq_mul_inv,div_le_iff₀ he,mul_comm δ B] at ht
  exact ht

theorem near_of_small (hη : 0 < η) (hx : 0 ≤ x)
    (h : x ≤ η → ∀ f : X → ℝ, (∀ z, |f z| ≤ 1) → |p.mean f - q.mean f| ≤ C*x) :
    Near p q (max C (2/η)*x) := by
  refine near_of_unit fun f hf => ?_
  rcases le_total x η with hs|hs
  · exact (h hs f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have h₂ : |p.mean f - q.mean f| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (p.abs_mean_bound hf) (q.abs_mean_bound hf)).trans_eq
      (by norm_num))
  exact h₂.trans ((div_le_iff₀ hη).mp (le_max_right C (2/η)) |>.trans
    (mul_le_mul_of_nonneg_left hs (le_trans (by positivity : 0 ≤ 2/η) (le_max_right _ _))))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (μ i)}
    {hq : Trace.Strict q} {b : ℝ} {M : ℕ}

theorem volume_of_small (hη : 0 < η) (hb : 0 < b)
    (h : ∀ i : ℕ, ∀ S : Finset Site, (S.card:ℝ)*((b^M)⁻¹)^i ≤ η →
      ∀ f : (↥S → A) → ℝ, (∀ z, |f z| ≤ 1) →
        |(table (μ i) (hp i) S).mean f - (table q hq S).mean f| ≤
          C*((S.card:ℝ)*((b^M)⁻¹)^i)) :
    VolumeAt hp hq b M (max C (2/η)) := by
  intro i S
  rw [mul_assoc]
  exact near_of_small hη (by positivity) (h i S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
