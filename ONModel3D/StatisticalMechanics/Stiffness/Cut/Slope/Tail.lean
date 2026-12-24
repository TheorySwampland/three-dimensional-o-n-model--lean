module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
import Mathlib.Tactic.Linarith

/-! The mean truncated two-point functions between a finite set and the
neighbours of a site are summable over all sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope

open MeasureTheory
open Local (pairCovariance star)
open Frozen (stretched)
open Mark (Axes)
open Directional (adjacent)
open scoped Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean truncated two-point functions of both colours between a finite set
and the neighbours of a site. -/
def tail (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (x : Site) : ℝ := ∑ y ∈ B, ∑ z ∈ star x, ∫ σ, pairCovariance β 0 E σ y z ∂ν.toMeasure

theorem tail_nonneg (hβ : 0 ≤ β) (B : Finset Site) (x : Site) : 0 ≤ tail β E ν B x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun σ => Local.pairCovariance_nonneg hβ E σ _ _

theorem summable_star {g : Site → ℝ} (hg : Summable g) :
    Summable fun x => ∑ z ∈ star x, g z := by
  have h (x : Site) : ∑ z ∈ star x, g z =
      g x + ∑ i : Fin 3, (g (x + Pi.single i 1) + g (x - Pi.single i 1)) := by
    rw [← Color.sum_adjacent]
    exact Finset.sum_insert (Directional.not_adjacent x)
  simp only [h]
  exact hg.add (summable_sum fun i _ => ((Equiv.addRight (Pi.single i 1 : Site)).summable_iff.mpr hg).add
    ((Equiv.subRight (Pi.single i 1 : Site)).summable_iff.mpr hg))

theorem summable_tail (hβ : 0 ≤ β) (hs : SignDecay β E ν) (B : Finset Site) :
    Summable (tail β E ν B) := by
  obtain ⟨c, hc, C, hC⟩ := hs
  have h1 (y : Site) : Summable fun x => ∑ z ∈ star x, C * stretched c (z - y) :=
    summable_star (((Equiv.subRight y).summable_iff.mpr (Frozen.summable_stretched hc)).mul_left C)
  refine Summable.of_nonneg_of_le (tail_nonneg hβ B) (fun x => ?_)
    (summable_sum (s := B) fun y _ => h1 y)
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  rw [Frozen.stretched_dist]
  exact hC y z

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope
end
