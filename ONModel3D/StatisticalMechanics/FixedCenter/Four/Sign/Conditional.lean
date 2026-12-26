module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Price
import Mathlib.Tactic

/-! The fixed-amplitude column bound in terms of conditional exponential
moments at both signs of the tilt. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor

open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] (S : Rotor V E)
  {c : V → ℝ} {R K : ℝ}

def moment (R : ℝ) (c : V → ℝ) := S.atAmp (fun z => tail R (linear c z))

theorem continuous_moment (R : ℝ) (c : V → ℝ) : Continuous (S.moment R c) :=
  S.continuous_atAmp ((continuous_tail R).comp (continuous_linear c))

theorem moment_nonneg (R : ℝ) (c : V → ℝ) (w : V → I) : 0 ≤ S.moment R c w := by
  rw [← S.atAmp_const w 0]
  exact S.atAmp_mono w fun _ => tail_nonneg _ _

theorem atAmp_sq_le (hR : 0 < R) (K : ℝ) (c : V → ℝ) (w : V → I) :
    S.atAmp (fun z => linear c z ^ 2) w ≤
      (4 * R) ^ 2 * (4 * K ^ 2 + 16 * Real.exp (-K) * S.moment R c w) := by
  refine (S.atAmp_mono (G := fun z => (4 * R) ^ 2 *
    (4 * K ^ 2 + 16 * Real.exp (-K) * tail R (linear c z))) w
    (fun z => square_le hR K _)).trans_eq ?_
  rw [atAmp_mul, atAmp_add, atAmp_const, atAmp_mul, moment]

theorem sum_atAmp (hc : ∀ i, 0 ≤ c i) (j : V) (hR : 0 < R) (hK : 0 ≤ K) (w : V → I) :
    ∑ i, c i * (S.P i w * S.Q i j w) ≤ price R K (S.P j w) (S.moment R c w) := by
  classical
  have hs := (S.model w).sum_le hc j hK
  simp only [Model.quadratic, S.model_P, S.model_Q, ← S.atAmp_sq] at hs
  have hp := (S.model w).p_nonneg j
  have hp1 := (S.model w).p_le_one j
  rw [S.model_P] at hp hp1
  exact hs.trans (cost_le hR hK hp hp1 (S.moment_nonneg _ _ w) (S.atAmp_sq_le hR K c w))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor
