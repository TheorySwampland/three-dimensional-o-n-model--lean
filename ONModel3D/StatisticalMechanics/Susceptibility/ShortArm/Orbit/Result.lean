module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Conditional
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Action

/-! The free wiring comparison for a translated observation cube.
The same frozen marks and the same component signs are used in the
numerator and the denominator. The test may take either sign. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open Cut (cube outer)

variable {N : ℕ+} {β : ℝ} {a j : Fin N}

theorem free (hβ : 0 ≤ β) (haj : a ≠ j) (h : ℝ) : Cut.Free β a j h := by
  intro Λ z r hi w hw hfield D hD ψ hψ F c hF hc
  let B := outer Λ (cube z r)
  have h₁ := Exchange.continuous_term β a w B D
    (hψ.cont.mul (hF.comp (continuous_take hi)))
  have h₂ := Exchange.continuous_term β a w B D hψ.cont
  refine compare a hi D h₁ h₂ (c := c) fun σ => ?_
  have hd := Cross.data hβ haj h z r (Component.rep D) σ
  exact conditional hβ a hi hw hD hψ σ (Cross.profile β a j h z r σ)
    (Resample.outside β w z r σ) (Cross.action_put β a j h haj hi hfield σ)
    (hc ↥Λ _ _ hd)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
