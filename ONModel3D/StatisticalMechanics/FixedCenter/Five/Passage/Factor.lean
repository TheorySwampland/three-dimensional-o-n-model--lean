module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Sum

/-! Combine the costs of the two experiments on a single time slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Finset
open Schedule (noise noise_pos noise_step noise_le_half noise_end level size copies)
variable {C D t b h Y L K M s X W H ε CL : ℝ} {R n J : ℕ} {Z f : ℝ → ℝ}

def costFactor (D CL C : ℝ) := 5*C + 2*(1+4*surcharge D CL)

theorem factor_one (hD : 0 ≤ D) (hCL : 1 ≤ CL) (hC : 0 ≤ C) : 1 ≤ costFactor D CL C := by
  unfold costFactor
  linarith only [hC,surcharge_pos hD hCL]

theorem reprice (hD : 0 ≤ D) (hCL : 1 ≤ CL) (hY : 0 ≤ Y) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hR : 0 < R) (hx : 0 ≤ X) :
    C*(R*(1+K)^2*(5*(Y+H+X))) + 2*((1+4*surcharge D CL)*(1+K)*(Y+X)) ≤
      costFactor D CL C * R * (1+K)^2 * (Y+H+X) := by
  have hk : 1+K ≤ (1+K)^2 := le_self_pow₀ (by linarith) (by decide)
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : 1+K ≤ R*(1+K)^2 := hk.trans (le_mul_of_one_le_left (sq_nonneg _) hr)
  have hc := surcharge_pos hD hCL
  have he := mul_le_mul h₁ (by linarith : Y+X ≤ Y+H+X)
    (by positivity) (by positivity)
  unfold costFactor
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+4*surcharge D CL)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
