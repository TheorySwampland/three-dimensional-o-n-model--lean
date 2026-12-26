module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Stationary
import Mathlib.Tactic

/-! The opposite-layer law on a periodic cylinder is the square of the
normalized affinity amplitude against stationary independent layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory Affinity
open PhaseDiagram (torusPartition)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β : ℝ} {r : ℕ}

theorem density_opposite (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (z : Layer N L × Layer N L) :
    stationaryDensity β (half L r) (half L r) z = U N L β r z ^ 2 := by
  change _ = (Stationary.P N L β (half L r) z.1 z.2 / Real.sqrt (Shape.theta N L β r)) ^ 2
  rw [div_pow,Real.sq_sqrt (Shape.theta_pos N hβ hL hr).le,stationaryDensity,
    ← two_mul,twice hL,Shape.theta,sq]

variable {n : ℕ} [NeZero n]

theorem shape_partition (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (hn : n = r*L.val) :
    Shape.Z N L β r = torusPartition N β (prismMap n L.val) := by
  have hh := Affinity.half_pos hL hr
  have he := twice hL r
  rw [Shape.Z,← hn,partition N L hβ (by omega : 2 ≤ n)]

theorem opposite (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (hn : n = r*L.val) :
    MeasurePreserving (read (half L r)) (law N L β n)
      ((Facing.independent N L β).withDensity
        (fun z => ENNReal.ofReal (U N L β r z ^ 2))) := by
  have hp := Affinity.half_pos hL hr
  have he : n = half L r + half L r := by rw [← two_mul,twice hL,hn]
  simpa only [density_opposite hβ hL hr] using stationary N L hβ hp hp he

theorem integral_opposite (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (hn : n = r*L.val) {F : Layer N L × Layer N L → ℝ} (hF : Measurable F) :
    (∫ σ, F (read (half L r) σ) ∂law N L β n) =
      ∫ z, F z * U N L β r z ^ 2 ∂Facing.independent N L β :=
  test_density (opposite N hβ hL hr hn) ((U N L β r).continuous.pow 2).measurable
    (fun _ => sq_nonneg _) hF

theorem event_opposite (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (hn : n = r*L.val) {S : Set (Layer N L × Layer N L)} (hS : MeasurableSet S) :
    (law N L β n).real (read (half L r) ⁻¹' S) =
      ∫ z in S, U N L β r z ^ 2 ∂Facing.independent N L β :=
  event_density (opposite N hβ hL hr hn)
    (((U N L β r).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun _ => sq_nonneg _) hS

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
