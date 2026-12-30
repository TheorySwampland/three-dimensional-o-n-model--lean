module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Local

/-! Transport the two independent spatial restrictions back to
the unit chart. The preimages form an increasing measurable
exhaustion even at the totalized pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (duration)

def physical (s : ℝ) (q : Point 2) := (-√s)⁻¹ • q

def positions (t s : ℝ) (v : Coordinates) : Point 2 × Point 2 :=
  (physical s v.1.2, mapped t s (physical s v.1.2) v.1.1 v.2)

def region (t s R : ℝ) : Set Coordinates :=
  {v | ‖positions t s v‖ ≤ R}

theorem physical_atPoint {s : ℝ} (hs : 0 < s) (x : Point 2) :
    physical s (atPoint s x) = x := by
  rw [physical, atPoint, inv_smul_smul₀ (neg_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')]

theorem positions_measurable (t s : ℝ) : Measurable (positions t s) := by
  unfold positions
  simp only [physical, mapped, path, chartScale, atPoint, shiftTime, Motion.denominator,
    D, Q, quadratic_dot, dotProduct]
  fun_prop

theorem measurable_region (t s R : ℝ) : MeasurableSet (region t s R) :=
  measurableSet_le (positions_measurable t s).norm measurable_const

theorem region_atPoint {s : ℝ} (hs : 0 < s) (t R u : ℝ) (x z : Point 2) :
    ((u, atPoint s x), z) ∈ region t s R ↔
      x ∈ Metric.closedBall 0 R ∧ mapped t s x u z ∈ Metric.closedBall 0 R := by
  simp only [region, mem_ofPred_eq, positions, physical_atPoint hs, Prod.norm_def, max_le_iff,
    Metric.mem_closedBall, dist_zero_right]

theorem region_mono (t s : ℝ) : Monotone (region t s) :=
  fun _ _ h _ hv => le_trans hv h

theorem region_all (t s : ℝ) : ⋃ R, region t s R = univ := by
  ext v
  exact iff_of_true (mem_iUnion.mpr ⟨‖positions t s v‖, show ‖positions t s v‖ ≤ ‖positions t s v‖ from le_rfl⟩) (mem_univ _)

def boxIntegral (R : ℝ) := localIntegral (Metric.closedBall 0 R) (Metric.closedBall 0 R)

def gate (R : ℝ) (x : Point 2) (f : Point 2 → ℝ) (y : Point 2) :=
  (Metric.closedBall 0 R).indicator (fun _ => (Metric.closedBall 0 R).indicator f y) x

theorem box_integral_eq (R : ℝ) (f : Coordinates → ℝ) :
    boxIntegral R f = ∫ r, ∫ x, ∫ y, gate R x (fun p => f ((r, x), p)) y
      ∂volume ∂volume ∂duration := by
  unfold boxIntegral localIntegral
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Point 2) R
  · simp only [gate, indicator_of_mem hx, integral_indicator measurableSet_closedBall]
  simp only [gate, indicator_of_notMem hx, integral_zero]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
