module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Torus
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Moment

/-! The positive-field square-root lower bound of response/scale.md (1),
in the transverse-kernel normalization used for the radial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Filter
open Stiffness.Slab (fieldKernel)
open PhaseDiagram.Threshold (Side)

variable {N : ℕ+} {i j k : Fin N} {β h : ℝ}

/-- At a point of divergent susceptibility the periodic zero-field rows
eventually exceed every bound independent of the side. Thus the finite
Riccati estimate rules out a small sum of positive-field square roots. -/
theorem lower (hN : 3 ≤ N.val) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : β ∈ divergenceSet N) (hh : 0 < h) :
    1 / 4 ≤ h * ∑' x, Real.sqrt (fieldKernel β i j h x) := by
  have h2 : 2 ≤ N.val := by omega
  have he : ∀ᶠ L : Side in atTop, 1 / h + (h ^ 2)⁻¹ < Mass.periodic i j β L 0 :=
    (Mass.tendsto_zero_field h2 hd).eventually (eventually_gt_atTop _)
  refine ge_of_tendsto ((Kernel.sqrt_limit h2 hij hd.1 hh).2.const_mul h) ?_
  filter_upwards [he] with L hl
  exact le_of_not_gt fun hs => hl.not_ge (torus_bound hij hik hjk hd.1 hh hs)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
