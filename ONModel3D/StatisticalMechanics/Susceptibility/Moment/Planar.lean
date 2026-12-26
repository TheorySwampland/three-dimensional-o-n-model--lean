module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Accumulate.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Compare.Result

/-! All-radius lower powers of the free susceptibility and strict field stiffness of the XY model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment

open MeasureTheory Filter PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {i j : Fin N}

/-- The argument of xy-cft/growth.md, retaining the logarithmic loss on the plates. -/
theorem lower : Lower := Accumulate.lower Mask.envelope

/-- The lower bound is uniform over the full set of divergent temperatures. -/
theorem strict :
    ∃ γ c h₀ : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < c ∧ 0 < h₀ ∧
      ∀ β ∈ divergenceSet 2, ∀ h ∈ Set.Ioc (0:ℝ) h₀, c*h^γ ≤ planar β h := by
  obtain ⟨C,hC,hr⟩ := Ray.bound
  obtain ⟨D,hD,hs⟩ := Velocity.steps hC hr
  obtain ⟨γ,c,h₀,hγ,hγ',hc,hh₀,hu⟩ := Power.strict hD hs lower
  refine ⟨γ,c/216,h₀,hγ,hγ',by positivity,hh₀,?_⟩
  intro β hd h hh
  linarith only [(hu h hh).trans (Compare.planar hd hh.1)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment
end
