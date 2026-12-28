module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Physical axial two-point values of one heated field. The profile
is recovered from that law, without further subsequence choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open QFTInfra.Foundation
open Stress (position)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {r η c C : ℝ}

/-- Full two-component covariance on the first coordinate axis. -/
def profile (P : FieldLaw 2) (r : ℝ) : ℝ := kernel P (Pi.single 0 r)

theorem position_axis {a : ℕ → Spacing} {y : ℕ → ℕ}
    (ht : Tendsto (fun i => (a i).val * y i) atTop (𝓝 r)) :
    Tendsto (fun i => position (a i) (Pi.single 0 (y i : ℤ))) atTop
      (𝓝 (Pi.single 0 r : Point 2)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = 0
  · subst j
    simpa only [position, Pi.single_eq_same, Int.cast_natCast] using ht
  simp [position, hj]

/-- Arbitrary choices of rounded lattice distance have the same limit. -/
theorem tendsto_axial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hr : 0 < r) {y : ℕ → ℕ} (hy : Tendsto (fun i => (y i : ℝ) / u i) atTop (𝓝 r)) :
    Tendsto (fun i => (probeUnit ν S p (reciprocal (u i) (h.pos i))).val ^ 2 *
      axial (row T q (u i)) (y i)) atTop (𝓝 (profile P r)) := by
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  have hb := (eventually_band hT hq h.strict.tendsto_atTop).mono fun _ hi => Length.in_band hi
  refine tendsto_kernel hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated hx
    (position_axis (y := y) ?_)
  simpa only [reciprocal, div_eq_inv_mul] using hy

theorem axis_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) :
    AxisLimit ν S p T q u h.pos (profile P) := by
  intro r hr
  exact tendsto_axial hν hS hp h hT hq hr (y := fun i => ⌊r * (u i : ℝ)⌋₊)
    ((tendsto_nat_floor_mul_div_atTop hr.le).comp
      (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop))

/-- The monotonicity is in the separation, within each heated row. -/
theorem profile_antitone (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) :
    AntitoneOn (profile P) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hl := axis_limit hν hS hp h hT hq
  refine le_of_tendsto_of_tendsto (hl y hy) (hl x hx) ?_
  filter_upwards [eventually_band hT hq h.strict.tendsto_atTop] with i hi
  exact mul_le_mul_of_nonneg_left ((free_regular (Length.in_band hi)).axial_antitone
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg (u i))))) (sq_nonneg _)

/-- The two strict powers in (3) on the entire positive axis. -/
theorem strict_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (ha : Anchor ν S p T q u h.pos)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    Strict (profile P) η :=
  (axis_limit hν hS hp h hT hq).strict ha hT hq h.strict.tendsto_atTop hz hg hη hc hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
