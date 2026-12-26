module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Trace
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Square

/-! The density of a stationary pair relative to independent layers has squared norm equal to the heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem event_sq (hβ : 0 ≤ β) (hm : 0 < m)
    {A : Set (Layer N L × Layer N L)} (hA : MeasurableSet A) :
    (pair N L β m).real A ^ 2 ≤
      Spectral.theta N L β (Vacuum.lead N L β) (2*m) *
        ((law N L β).prod (law N L β)).real A := by
  classical
  have hp : MemLp (fun z => P N L β m z.1 z.2) 2 ((law N L β).prod (law N L β)) :=
    (continuous_P N L β m).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hi : MemLp (A.indicator (1 : Layer N L × Layer N L → ℝ)) 2 ((law N L β).prod (law N L β)) :=
    (memLp_const (1:ℝ)).indicator hA.nullMeasurableSet
  have he (z : Layer N L × Layer N L) : (A.indicator (1 : Layer N L × Layer N L → ℝ) z)^2 = A.indicator 1 z := by
    by_cases hz : z ∈ A <;> simp [hz]
  rw [theta_square N L hβ hm, ← integral_indicator_one hA, integral_pair]
  refine (Four.Elliptic.sq_integral_mul_le hp hi).trans_eq ?_
  simp only [he, integral_indicator_one hA]

theorem one_le_theta (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) :
    1 ≤ Spectral.theta N L β (Vacuum.lead N L β) (2*m) := by
  have := pair_probability N L β hm
  simpa only [probReal_univ, one_pow, mul_one] using
    event_sq (N := N) (L := L) hβ hm MeasurableSet.univ

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
