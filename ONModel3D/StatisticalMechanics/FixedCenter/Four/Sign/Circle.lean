module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Mixture
import Mathlib.Tactic

/-! Average first at fixed longitudinal amplitudes, then in the two-axis
rotor. The only remaining observables are longitudinal products, the
magnetization of the marked vertex and two linear exponential moments. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor

open LeeYang
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] (S : Rotor V E)
  {c : V → ℝ} {R K : ℝ}

theorem column (hc : ∀ i, 0 ≤ c i) (j : V) (hR : 0 < R) (hK : 0 ≤ K) :
    ∑ i, c i * (mean S.action (fun η => (η i).val 0) *
      mean S.action (fun η => (η i).val 0 * (η j).val 0)) ≤
      price R K (mean S.action (fun η => (η j).val 0))
        (mean S.action (fun η => tail R (projection c 0 η))) := by
  let F (i : V) (w : V → I) := c i * (S.P i w * S.Q i j w)
  have hF (i) : Continuous (F i) :=
    continuous_const.mul ((S.continuous_P i).mul (S.continuous_Q i j))
  have hG : Continuous (fun w => price R K (S.P j w) (S.moment R c w)) := by
    unfold price
    exact continuous_const.mul ((continuous_const.mul
      (continuous_const.add (S.continuous_P j))).add (continuous_const.mul (S.continuous_moment R c)))
  have he := S.mix_mono (f := fun w => ∑ i, F i w) (continuous_finsetSum _ (fun i _ => hF i))
    hG (S.sum_atAmp hc j hR hK)
  rw [mix_sum _ _ hF, mix_price _ R K (S.continuous_P j) (S.continuous_moment R c),
    mix_P, mix_moment] at he
  refine le_trans ?_ he
  refine Finset.sum_le_sum fun i _ => ?_
  unfold F
  rw [mix_mul, ← S.mix_P, ← S.mix_Q]
  exact mul_le_mul_of_nonneg_left (S.positive i j) (hc i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor
