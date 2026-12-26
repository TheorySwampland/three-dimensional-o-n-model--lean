module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Point

/-! The auxiliary translations cost nothing in the prices of the separate sides, because
all the active rows there are differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset
open Module
open Cumulant.Count (Index position value_pair pair point)
open Table.Position (energy rankAt linear value)

variable {ι : Type} [Fintype ι] {x : ι → Site} {A : Finset ι} {t L : ℝ}

open Cumulant.Count (fullEnergy fullPrice)

theorem value_translate (x : ι → Site) (z : Site) (k : Index ι) :
    value (coefficients ι) (constants ι) (position (fun i => x i + z)) k =
      value (coefficients ι) (constants ι) (position x) k := by
  rcases k with ⟨i,j,a⟩ | ⟨b,j⟩
  · rw [coefficients, constants, value_pair, value_pair]
    refine congrArg _ (funext fun c => ?_)
    simp only [Pi.sub_apply, point, position, Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]
  · simp [value, coefficients, Cumulant.Count.rows]

theorem energy_translate (x : ι → Site) (z : Site) (L : ℝ) :
    fullEnergy L (fun i => x i + z) = fullEnergy L x := by
  change energy (coefficients ι) (constants ι) L (position (fun i => x i + z)) =
    energy (coefficients ι) (constants ι) L (position x)
  have he : value (coefficients ι) (constants ι) (position (fun i => x i + z)) =
      value (coefficients ι) (constants ι) (position x) := funext (value_translate x z)
  unfold energy rankAt
  rw [he]

theorem price_translate (x : ι → Site) (z : Site) (L : ℝ) :
    fullPrice L (fun i => x i + z) = fullPrice L x := by
  rw [fullPrice, fullPrice, energy_translate]

theorem price_empty [IsEmpty ι] (x : ι → Site) (L : ℝ) : fullPrice L x = 1 := by
  have h (u : ℝ) : rankAt (coefficients ι) (constants ι) (position x) u = 0 := by
    exact Nat.eq_zero_of_le_zero ((Table.Position.rankAt_le _ _ _ _).trans (by simp))
  change Real.exp ((1 - 1/10^4) * energy (coefficients ι) (constants ι) L (position x) / 2) = 1
  simp [energy,h]

/-- A uniform bound on all pair differences of a finite configuration. -/
theorem bounded (x : ι → Site) : ∃ T : ℕ, ∀ i j, x i ∈ Cumulant.ball (x j) T := by
  let d := fun p : ι × ι × Fin 3 => (x p.1 p.2.2 - x p.2.1 p.2.2).natAbs
  refine ⟨univ.sup d,fun i j c => ?_⟩
  have h := Int.ofNat_le.2 (le_sup (f := d) (mem_univ (i,j,c)))
  simpa only [d, Int.natCast_natAbs] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
