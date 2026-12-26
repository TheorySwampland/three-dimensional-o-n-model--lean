module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Mixed
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Definition

/-! The two pressure bounds for the tilted four-axis law in centerstep/axis.md.
The fourth-order reading of the two squared radii is an explicit combination
of six coordinate-plane fourth harmonics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Filter PhaseDiagram
open LeeYang (mean)
open Moderate (planar)

variable {N : ℕ+} {a b c d : Fin N} {β : ℝ}

theorem four_eq (a b c d : Fin N) (s : Spin N) :
    Split.four (planar a b s) (planar c d s) =
      2 / 3 * ((fourth a c s + fourth a d s) + (fourth b c s + fourth b d s)) +
        1 / 3 * (-fourth a b s + -fourth c d s) := by
  simp only [Split.four, planar, fourth_eq]
  ring

theorem radial_upper (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Upper β power (fun s => Split.four (planar a b s) (planar c d s)) := by
  have h₁ := (fourth_upper hN hβ hp hab hac).add (fourth_upper hN hβ hp hab had)
  have h₂ := (fourth_upper hN hβ hp hab hbc).add (fourth_upper hN hβ hp hab hbd)
  have h₃ := (fourth_negative hN hβ hp hab hab).add (fourth_negative hN hβ hp hab hcd)
  exact (((h₁.add h₂).scale (by norm_num : (0:ℝ) < 2 / 3)).add
    (h₃.scale (by norm_num : (0:ℝ) < 1 / 3))).congr fun s => (four_eq a b c d s).symm

/-- The pressure of the phase-averaged mixed harmonic, for the fourth moment
in the rotation step. -/
theorem radial_pressure (hN : 10 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
      Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
        Real.exp (s * ∑ x, Split.four (planar a b (σ x)) (planar c d (σ x))))) ≤
          C * s ^ (4 * r / (2 + r)) * Fintype.card (DyadicTorus k) :=
  (radial_upper (by omega) hβ hp hab hac had hbc hbd hcd).log_bound

theorem difference_upper (hN : 4 ≤ N.val) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hcd : c ≠ d) :
    Upper β r (fun s => planar a b s - planar c d s) := by
  refine ((easy_upper hp).add (easy_negative hN hp hab hcd)).congr fun s => ?_
  rw [easy, easy]
  ring

/-- The difference of the two squared radii has the easy-plane exponent. -/
theorem plane_difference_pressure (hN : 10 ≤ N.val) (_hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
      Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
        Real.exp (s * ∑ x, (planar a b (σ x) - planar c d (σ x))))) ≤
          C * s ^ r * Fintype.card (DyadicTorus k) :=
  (difference_upper (by omega) hp hab hcd).log_bound

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
