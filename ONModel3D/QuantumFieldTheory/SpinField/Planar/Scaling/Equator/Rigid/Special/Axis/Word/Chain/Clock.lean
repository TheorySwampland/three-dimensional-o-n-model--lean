module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexAnalytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The magnetic clock is norm-holomorphic at every strictly positive
depth. A uniform Schwarz estimate on its vector orbits suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory NonGaussian Margin
open Recovery.Plane (space vacuum Realization)
open Equator.Loop.Time
open Metric Set
open scoped Topology ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Clock (C : ℂ → E →L[ℂ] E) (Ω : E) : Prop where
  unit : ‖Ω‖ = 1
  zero : C 0 = 1
  add : ∀ {z w : ℂ}, 0 ≤ z.im → 0 ≤ w.im → C (z+w) = C z * C w
  adjoint : ∀ {z : ℂ}, 0 ≤ z.im → C (-conj z) = star (C z)
  fixed : ∀ {z : ℂ}, 0 ≤ z.im → C z Ω = Ω
  bound : ∀ {z : ℂ}, 0 ≤ z.im → ‖C z‖ ≤ 1
  strong : ∀ x, ContinuousOn (fun z => C z x) {z : ℂ | 0 ≤ z.im}
  orbit : ∀ x, DifferentiableOn ℂ (fun z => C z x) {z : ℂ | 0 < z.im}

variable {C : ℂ → E →L[ℂ] E} {Ω : E}

theorem Clock.differentiable (h : Clock C Ω) :
    DifferentiableOn ℂ C {z : ℂ | 0 < z.im} := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply Reconstruction.differentiable_operator_of_matrix ho C
  · intro z hz
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    have hb (x : E) (w : ℂ) (hw : 0 < w.im) : ‖C w x‖ ≤ ‖x‖ :=
      ((C w).le_of_opNorm_le (h.bound hw.le) _).trans_eq (one_mul _)
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun w => (2/r) * dist w z) (𝓝 z) (𝓝 0) := by
      simpa using ((continuous_id.dist (continuous_const (y := z))).tendsto z).const_mul (2/r)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [ball_mem_nhds z hr] with w hw
    rw [dist_eq_norm_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have he : MapsTo (fun u => C u x) (ball z r) (closedBall (C z x) (2*‖x‖)) := by
      intro u hu'
      rw [mem_closedBall,dist_eq_norm_sub,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb x u (hu hu')) (hb x z hz))
    rw [sub_apply,← dist_eq_norm_sub]
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((h.orbit x).mono hu) he hw).trans_eq ?_
    ring
  intro x y
  exact (innerSL ℂ x).differentiable.comp_differentiableOn (h.orbit y)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem physical_clock : Clock (clock r hν hS ha hl hn hu hv ht he) (vacuum Q) where
  unit := Recovery.Plane.norm_vacuum Q
  zero := clock_zero r hν hS ha hl hn hu hv ht he
  add := clock_add r hν hS ha hl hn hu hv ht he
  adjoint := clock_star r hν hS ha hl hn hu hv ht he
  fixed := clock_vacuum r hν hS ha hl hn hu hv ht he
  bound := clock_norm r hν hS ha hl hn hu hv ht he
  strong := clock_continuous r hν hS ha hl hn hu hv ht he
  orbit := clock_holomorphic r hν hS ha hl hn hu hv ht he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
