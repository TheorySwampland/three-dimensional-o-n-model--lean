module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Step
import Mathlib.Tactic.Linarith

/-! At each fixed table choose a maximizing point of the dual envelope. The
comparison is pointwise in the table, so no measurable choice of maximizers
is needed. Integrating the angular inequality now gives one step on the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open LeeYang Real
open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_const)
open Split (x)
open scoped unitInterval

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E)
  {f : (V → ℝ) → ℝ} {t h : ℝ}

/-- The envelope evaluated on the first table of squared radii. -/
def test (f : (V → ℝ) → ℝ) (t : ℝ) (η : V → Spin 4) : ℝ :=
  envelope G.d f t (left G.d η)

omit [Fintype E] in
theorem continuous_test (hf : Continuous f) (t : ℝ) : Continuous (G.test f t) :=
  (continuous_envelope _ hf _).comp (continuous_left _)

theorem average_step (hf : Continuous f) (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t+h ≤ π/2) (q : V → I) :
    G.average t q (fun z => G.test f t (fill q z) - G.test f (t+h) (swing h (fill q z))) ≤
      G.average t q (fun z => 6912*h * mixed G.d (fill q z) +
        2048 * h ^ 2 * Fintype.card V) := by
  obtain ⟨a,ha,hmax⟩ := envelope_attained G.hd.1 hf t (x G.d q)
  have hc := continuous_fill_at q
  refine le_trans ?_ (G.penalty_step ht hh he q ha)
  refine G.average_mono _ _
    (((G.continuous_test hf t).comp hc).sub
      ((G.continuous_test hf (t+h)).comp ((continuous_swing h).comp hc)))
    ((((continuous_penalty a).comp ((continuous_left G.d).comp
      ((continuous_swing h).comp hc))).const_mul _).sub continuous_const) fun z => ?_
  rw [test, left_fill, hmax, test]
  linarith only [le_envelope hf (t+h) (left G.d (swing h (fill q z))) ha]

theorem mean_step (hf : Continuous f) (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t+h ≤ π/2) :
    mean (G.action t) (G.test f t) - mean (G.action (t+h)) (G.test f (t+h)) ≤
      (1728 * mean (G.action 0) (radial G.d)) * h + (2048 * Fintype.card V) * h ^ 2 := by
  let shifted := fun η => G.test f (t+h) (swing h η)
  have hc : Continuous shifted := (G.continuous_test hf _).comp (continuous_swing _)
  have hm : Continuous (fun η => 6912*h * mixed G.d η) := (continuous_mixed _).const_mul _
  have ha := G.continuous_action t
  have hn : mean (G.action t) (fun η => G.test f t η - shifted η) ≤
      mean (G.action t) (fun η => 6912*h * mixed G.d η + 2048 * h ^ 2 * Fintype.card V) :=
    G.mean_mono_of_average t ((G.continuous_test hf _).sub hc) (hm.add continuous_const)
      (G.average_step hf ht hh he)
  rw [mean_sub _ (G.continuous_test hf _) hc ha, mean_add _ hm continuous_const ha,
    mean_const_mul, mean_const ha] at hn
  rw [G.mean_add_angle]
  refine hn.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (G.mean_mixed_le t) hh]

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
