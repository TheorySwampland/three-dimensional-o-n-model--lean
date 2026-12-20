module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Wave

/-! Iterate the single Fourier multiplier on the compact momentum cube.
At the origin its coefficient is the lazy return moment,
ising-ii/random.md, lines 116–132. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real Infrared

def mode (j : ℕ) (x : Site) (p : Cube) := ((1+symbol p)/2) ^ j * wave x p

theorem continuous_mode (j : ℕ) (x : Site) : Continuous (mode j x) :=
  (((continuous_const.add continuous_symbol).div_const _).pow _).mul (continuous_wave x)

def coefficient (j : ℕ) (x : Site) := ∫ p, mode j x p ∂grid

theorem coefficient_zero (j : ℕ) : coefficient j 0 = lazyMoment j := by
  simp only [coefficient,mode,wave_zero,mul_one,lazyMoment]

theorem mode_succ (j : ℕ) (x : Site) (p : Cube) :
    mode (j+1) x p = (2:ℝ)⁻¹ * mode j x p + (12:ℝ)⁻¹ *
      ∑ i, (mode j (x-step i) p + mode j (x+step i) p) := by
  simp only [mode,← mul_add,← Finset.mul_sum,pow_succ]
  rw [mul_assoc,← wave_step]
  ring

theorem coefficient_succ (j : ℕ) (x : Site) :
    coefficient (j+1) x = (2:ℝ)⁻¹ * coefficient j x + (12:ℝ)⁻¹ *
      ∑ i, (coefficient j (x-step i) + coefficient j (x+step i)) := by
  have hi (x : Site) : Integrable (mode j x) grid :=
    (continuous_mode j x).integrable_of_hasCompactSupport (.of_compactSpace _)
  let F (i : Fin 3) (p : Cube) := mode j (x-step i) p + mode j (x+step i) p
  have hf (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (F i) grid :=
    (hi _).add (hi _)
  unfold coefficient
  simp only [mode_succ]
  rw [integral_add ((hi x).const_mul _) ((integrable_finsetSum _ hf).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hf]
  simp only [F,integral_add (hi _) (hi _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
