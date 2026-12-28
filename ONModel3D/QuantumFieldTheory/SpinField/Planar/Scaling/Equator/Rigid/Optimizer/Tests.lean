module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Detect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Optimize the scalar weight at one fixed angle. The posterior
bound is chosen before the angle and the polynomial. The resulting
uniform quadratic cost permits a subsequent angular localization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real Filter Set Polynomial
open scoped Topology

def response (F P : ℝ → ℝ) (s c b : ℝ) (p q v : ℝ[X]) (M t : ℝ) :=
  (π / 2 * (t * v.coeff 1 * P s - q.coeff 1) - expense F P s c b p q v M t) / (2 * π)

/-- A trial for every finite scalar weight and polynomial variation.
The two terms in the response are the center derivative and the
integrated norm excess on the two edges. -/
def Variations (d : ℝ → ℝ → ℝ) (F P : ℝ → ℝ) (s M : ℝ) : Prop :=
  ∀ c ∈ Ioo (0 : ℝ) 1, ∀ (t b : ℝ) (p q v : ℝ[X]), q.coeff 0 = 0 → v.coeff 0 = 0 →
    Below d c (response F P s c b p q v M t)

variable {F P : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {s M : ℝ}

private theorem trial_limit (B G V D M L t : ℝ) :
    Tendsto (fun ε => (π / 2 * (t * V * D) - (B + ε) -
      (exp (12 * ε) * (1 + 6 * ε + 2*t*(π / 4 * V * D - G) + 2*t^2*M^2*L) - 1)) /
      (2 * π)) (𝓝[>] 0) (𝓝 ((2*t*G - t^2*(2*M^2*L) - B) / (2 * π))) := by
  let f := fun ε => (π / 2 * (t * V * D) - (B + ε) -
    (exp (12 * ε) * (1 + 6 * ε + 2*t*(π / 4 * V * D - G) + 2*t^2*M^2*L) - 1)) /
      (2 * π)
  have h : Continuous f := by unfold f; fun_prop
  have he : f 0 = (2*t*G - t^2*(2*M^2*L) - B) / (2 * π) := by
    simp only [f, mul_zero, exp_zero]
    ring
  rw [← he]
  exact h.continuousWithinAt

theorem Variations.tests (hv : Variations d F P s M) (hf : Density F)
    (h₂ : ContDiff ℝ 2 F) (hP : Band P) (hM : ∀ x, |P x| ≤ M) :
    Tests d F P s := by
  intro k
  obtain ⟨v, hk⟩ := represents k
  obtain ⟨L, hL⟩ := uniform_price hk.1
  have h₀ := hL.1
  refine ⟨2 * M^2 * L, by positivity, ?_⟩
  intro c hc t z hz
  have hlim := trial_limit (bias F s c) (gain P s k c) (v.coeff 1) (P s) M L t
  obtain ⟨ε, he, hl⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (hlim.eventually_const_lt hz)).exists
  obtain ⟨b, p, q, hq, ha, hb, hu⟩ := envelope hf h₂ s hc he
  have hp := expense_bound hf h₂ hP hk hL hM hc he hb hu t
  apply hv c hc t b p q v hq hk.1 z
  exact lt_of_lt_of_le hl (div_le_div_of_nonneg_right
    (sub_le_sub (by linarith only [ha]) hp) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
