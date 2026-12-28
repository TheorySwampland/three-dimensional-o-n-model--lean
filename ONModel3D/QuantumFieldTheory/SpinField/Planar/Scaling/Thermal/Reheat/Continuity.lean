module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import NonzeroQFT.EuclideanCutoff

/-! Continuity of the raw two-point readings on the complement of
the contact point. Neither a positive anchor nor bounds on the
correlation length are used in the displacement estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Stress (position)
open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite tendsto_latticePoint_translationSite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}


theorem kernel_continuousAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    {X : Point 2} (hX : X ≠ 0) : ContinuousAt (kernel P) X := by
  let a i := reciprocal (u i) (h.pos i)
  let x (Y : Point 2) (i : ℕ) := translationSite (a i).val Y
  have ha := vanishing_reciprocal h.strict h.pos
  have hb := (eventually_band hT hq h.strict.tendsto_atTop).mono fun _ hi => Length.in_band hi
  have hx (Y : Point 2) : Tendsto (fun i => position (a i) (x Y i)) atTop (𝓝 Y) :=
    tendsto_latticePoint_translationSite (a := fun i => (a i).val)
      ⟨fun i => (a i).property, ha⟩ Y
  have hl (Y) (hY : Y ≠ 0) := tendsto_kernel hν hS hp ha hb h.heated hY (hx Y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := near hν hS hp ha hb hX (hx X) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds X hδ, eventually_ne_nhds hX] with Y hY hy
  refine lt_of_le_of_lt (le_of_tendsto ((hl Y hy).dist (hl X hX)) ?_) (half_lt_self hε)
  filter_upwards [hd, ((hx Y).dist tendsto_const_nhds).eventually_le_const
    (show dist Y X < δ from hY)] with i hi ht
  exact (Real.dist_eq _ _).trans_le (hi (x Y i) ht)

theorem profile_continuousAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    {r : ℝ} (hr : 0 < r) : ContinuousAt (profile P) r := by
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  have hc : Continuous (fun t : ℝ => (Pi.single 0 t : Point 2)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · simp [hj]
      exact continuous_id
    simp [hj, continuous_const]
  exact (kernel_continuousAt hν hS hp h hT hq hx).comp (f := fun t => Pi.single 0 t)
    hc.continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
