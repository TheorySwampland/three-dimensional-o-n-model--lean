module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Rank
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Sum

/-! An upper bound for the position price by a product of separate prices for the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset
open Module
open Cumulant.Count (Index position value_pair pair point)
open Table.Position (energy rankAt linear value)

variable {ι : Type} [Fintype ι] {x : ι → Site} {A : Finset ι} {t L : ℝ}

open Cumulant.Count (fullEnergy fullPrice)
open Table.Position (rankAt_integrable)

theorem Closed.energy_le [DecidableEq ι] (h : Closed x L A) (hL : 1 ≤ L) :
    fullEnergy L x ≤ fullEnergy L (fun i : ↥A => x i) + fullEnergy L (fun i : ↥(Aᶜ) => x i) := by
  have hi {ι : Type} [Fintype ι] (x : ι → Site) := rankAt_integrable (coefficients ι)
    (constants ι) (position x) le_rfl hL
  let u := fun i : ↥A => x i
  let v := fun i : ↥(Aᶜ) => x i
  change energy (coefficients ι) (constants ι) L (position x) ≤
    energy (coefficients ↥A) (constants ↥A) L (position u) +
      energy (coefficients ↥(Aᶜ)) (constants ↥(Aᶜ)) L (position v)
  rw [energy, energy, energy, ← intervalIntegral.integral_add (hi u) (hi v)]
  refine intervalIntegral.integral_mono_on hL (hi x) ((hi u).add (hi v)) fun t ht => ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans ht.1)
  rw [← Nat.cast_add]
  exact Nat.cast_le.2 (h.mono ht.2).rank_le

theorem Closed.price_le [DecidableEq ι] (h : Closed x L A) (hL : 1 ≤ L) :
    fullPrice L x ≤ fullPrice L (fun i : ↥A => x i) * fullPrice L (fun i : ↥(Aᶜ) => x i) := by
  simp only [fullPrice, ← Real.exp_add, Real.exp_le_exp]
  linarith [h.energy_le hL]

theorem Closed.square_le [DecidableEq ι] (h : Closed x L A) (hL : 1 ≤ L) :
    fullPrice L x ^ 2 ≤
      fullPrice L (fun i : ↥A => x i) ^ 2 * fullPrice L (fun i : ↥(Aᶜ) => x i) ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h.price_le hL) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
