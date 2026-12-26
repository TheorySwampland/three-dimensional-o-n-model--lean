module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Limit
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Comparison
import Mathlib.Tactic

/-! The equal-period double-cover bound closes the uniform heat estimate on face-diagonal quotients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

variable {β P₀ c ε : ℝ}

theorem double_cover (N R : ℕ+) (hβ : 0 ≤ β) (hr : Even R.val) :
    Cyclic.heat N R β R.val ≤ Spectral.partition N R β R.val ^ 2 := by
  have h₂ : 2 ≤ R.val := by
    obtain ⟨i,hi⟩ := hr
    have := R.pos
    omega
  refine le_of_tendsto_of_tendsto (Cyclic.heat_limit N R β R.val)
    ((Cyclic.total_limit N R hβ h₂).pow 2) (Eventually.of_forall fun n => ?_)
  exact Diagonal.heat_le R β (Cyclic.point N n) (Cyclic.weight N n) hr

theorem bound_of_limit (hβ : 0 ≤ β)
    (h : Tendsto (fun L : ℕ+ => (Real.log (Spectral.partition N L β L.val) -
      (L.val:ℝ)^3 * P₀) / L.val) Shape.widths (𝓝 0))
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ p : ℕ, c * L.val ≤ p → p ≤ L.val →
      Cyclic.heat N L β p ≤ Real.exp (ε * L.val) *
        Spectral.partition N L β L.val ^ ((2 * (p : ℝ)) / L.val) :=
  limit hβ h (fun R => double_cover N R hβ) hc hε

theorem bound (hβ : 0 ≤ β) (h : Input N β P₀) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ p : ℕ, c * L.val ≤ p → p ≤ L.val →
      Cyclic.heat N L β p ≤ Real.exp (ε * L.val) *
        Spectral.partition N L β L.val ^ ((2 * (p : ℝ)) / L.val) :=
  bound_of_limit hβ h.2 hc hε

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
