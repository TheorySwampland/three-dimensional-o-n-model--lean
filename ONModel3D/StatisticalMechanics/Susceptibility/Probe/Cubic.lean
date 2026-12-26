module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Leg
import Mathlib.Algebra.QuadraticDiscriminant

/-! The third logarithmic derivative inequality in three arbitrary causal
directions. Its discriminant form allows repeated directions and vanishing
curvatures, as in stable.md (4) and probe.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open PhaseDiagram.Decay.Product (sheared_causal)

/-- The discriminant of the Rayleigh inequality after a first order factor. -/
theorem cubic_discriminant {a b c d e f g : ℝ}
    (h : ∀ r : ℝ, (d+r*g) * (1+r*c) ≤ (b+r*f) * (a+r*e)) :
    (g - a*f - b*e - c*d + 2*a*b*c)^2 ≤ 4*(a*b-d)*(a*c-e)*(b*c-f) := by
  have hd := discrim_le_zero (a := e*f-c*g) (b := a*f+b*e-g-c*d) (c := a*b-d)
    fun r => by linarith only [h r]
  rw [discrim] at hd
  linear_combination hd

variable {N : ℕ+} {V : Type} [Fintype V] {H : (V → Spin N) → ℝ}
  {j : Fin N} {u v w : Axis V N → ℝ}

/-- The negative of the second logarithmic derivative. -/
def curve (H : (V → Spin N) → ℝ) (j : Fin N) (u v : Axis V N → ℝ) :=
  moment H j [u] * moment H j [v] - moment H j [u,v]

/-- The third logarithmic derivative, with one variable available for a
weighted sum of insertions. -/
def cubic (H : (V → Spin N) → ℝ) (j : Fin N) (u v w : Axis V N → ℝ) :=
  moment H j [w,u,v] - moment H j [u] * moment H j [w,v] -
    moment H j [v] * moment H j [w,u] - moment H j [w] * moment H j [u,v] +
    2 * moment H j [u] * moment H j [v] * moment H j [w]

theorem cubic_sq [Nonempty V] (h : Admits j H)
    (hu : u ∈ causal V j) (hv : v ∈ causal V j) (hw : w ∈ causal V j) :
    cubic H j u v w ^ 2 ≤
      4 * curve H j u v * curve H j w u * curve H j w v := by
  have hr (r : ℝ) := sheared_causal h hu hv (l := [(r,w)]) (k := [])
    (by simpa using hw) (by simp)
  simp only [sheared_one h.1, moment_nil h.1] at hr
  unfold cubic curve
  rw [mul_comm (moment H j [w]) (moment H j [u]), mul_comm (moment H j [w]) (moment H j [v])]
  exact cubic_discriminant hr

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
