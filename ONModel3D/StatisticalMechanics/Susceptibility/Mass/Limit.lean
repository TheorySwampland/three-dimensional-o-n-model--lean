module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Derivative
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The zero-field transverse susceptibility is the full periodic
susceptibility divided by N. Its divergence removes the endpoint term
in the integrated finite-volume estimate of disorder/average.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (torusKernel fieldKernel)
open scoped Topology

variable {N : ℕ+} {β h C : ℝ} {i j : Fin N}

def periodic (i j : Fin N) (β : ℝ) (L : Side) (t : ℝ) : ℝ :=
  ∑ z, torusKernel i j β t (project L) z

theorem periodic_zero (i j : Fin N) (β : ℝ) (L : Side) :
    periodic i j β L 0 = Threshold.chi N β L / N := by
  rw [periodic, Threshold.chi, Threshold.whole, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨x, rfl⟩ := Threshold.project_surjective L z
  rw [Kernel.periodic_zero, Threshold.pair_eq]

theorem tendsto_zero_field (hN : 2 ≤ N.val) (hd : β ∈ divergenceSet N) :
    Tendsto (fun L : Side => periodic i j β L 0) atTop atTop := by
  have hs := ((Threshold.unbounded_iff hN).mp ((Common.divergence_iff hN).mp hd)).2
  have ht := Threshold.tendsto_chi_of_not_summable hN hd.1 hs
    (a := id) tendsto_const_nhds Kernel.tendsto_side
  simp only [periodic_zero]
  exact ht.atTop_div_const (by positivity)

theorem limit_bound (hN : 2 ≤ N.val) (hij : i ≠ j) (hd : β ∈ divergenceSet N)
    (hC : 0 < C) (hh : 0 < h)
    (hf : ∀ L : Side, 1 ≤ (periodic i j β L 0 ^ (-(11/5 : ℝ)) +
      11/5 * C * h ^ (6/5 : ℝ)) * periodic i j β L h ^ (11/5 : ℝ)) :
    1 ≤ (11/5 * C) ^ (5/3 : ℝ) * h ^ 2 * (∑' x, fieldKernel β i j h x) ^ (11/3 : ℝ) := by
  have h₀ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/5)).comp
    (tendsto_zero_field (i := i) (j := j) hN hd)
  have h₁ := (Kernel.tendsto_sum hN hij hd.1 hh).rpow_const (p := 11/5) (.inr (by norm_num))
  have hl := (h₀.add_const (11/5 * C * h ^ (6/5 : ℝ))).mul h₁
  rw [zero_add] at hl
  exact mass_power (by positivity) hh (tsum_nonneg (Kernel.nonneg hN hij hd.1 hh))
    (ge_of_tendsto' hl hf)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass
end
