module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! The powers for the four-plane recursion. The easy-plane exponent is chosen above 104/5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four

open Filter LeeYang PhaseDiagram

variable {N : ℕ+}

def Q : ℝ := 209/10
def r : ℝ := 209/169
def alpha : ℝ := 4/Q
def eta : ℝ := 5/2 * alpha - 3 * alpha^2
def harmonic : ℝ := 1/(1-eta)

theorem r_eq : r = Q / (Q - 4) := by norm_num [r, Q]

theorem r_alpha : r = 1/(1-alpha) := by norm_num [r, alpha, Q]

theorem phase_margin : (0.5009 : ℝ) < (4*alpha+2*eta)/3 := by norm_num [eta, alpha, Q]

/-- The log moment bound on the centered squared radius of one plane. -/
def PressureBound (β : ℝ) (a b : Fin N) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
    Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
      Real.exp (s * ∑ x, (Moderate.planar a b (σ x) - 2 / N)))) ≤
        C * s ^ r * Fintype.card (DyadicTorus k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four
end
