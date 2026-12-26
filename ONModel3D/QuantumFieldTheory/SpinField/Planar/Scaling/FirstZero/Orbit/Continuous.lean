module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Value
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Every fixed moment is a continuous reading of the dyadic tail.
A basic neighborhood selects the same set of indices at every nearby
ultrafilter. Repeated windows then give a measurable point reading
whenever the prescribed two-center limit exists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Collision.Split (bump bump_concentrates)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ} {F : Tail → FieldLaw 2}

theorem continuous_moment_on (h : ∀ U, Snapshot ν S z (F U) U) (p n : List RealTest) :
    Continuous (fun U => moment (F U) p n) := by
  refine continuous_iff_continuousAt.mpr fun U => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let s := {j | dist (moment (lawAt ν S z j) p n) (moment (F U) p n) < ε/2}
  have hs : s ∈ U.val := Metric.tendsto_nhds.mp ((h U).tendsto p n) _ (half_pos hε)
  have ho : IsOpen {V : Tail | s ∈ V.val} :=
    (ultrafilter_isOpen_basic s).preimage continuous_subtypeVal
  filter_upwards [ho.mem_nhds hs] with V hv
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto (((h V).tendsto p n).dist (tendsto_const_nhds (x := moment (F U) p n)))
  exact (show ∀ᶠ j in (V.val : Filter ℕ),
    dist (moment (lawAt ν S z j) p n) (moment (F U) p n) < ε/2 from hv).mono fun _ hj => hj.le

theorem continuous_repeated_on (h : ∀ U, Snapshot ν S z (F U) U) (k : ℕ) (f g : RealTest) :
    Continuous (fun U => repeated (F U) k f g) :=
  Complex.continuous_re.comp (continuous_moment_on h (List.replicate k f) (List.replicate k g))

theorem measurable_reading_on (h : ∀ U, Snapshot ν S z (F U) U) (k : ℕ) {x y : Point 2}
    (hr : ∀ U, RepeatLimit (F U) k x y (reading (F U) k x y)) :
    @Measurable Tail ℝ (borel Tail) _ (fun U => reading (F U) k x y) := by
  let : MeasurableSpace Tail := borel Tail
  refine measurable_of_tendsto_metrizable
    (f := fun n U => repeated (F U) k (bump x n) (bump y n))
    (fun n => (continuous_repeated_on h k (bump x n) (bump y n)).borel_measurable) ?_
  exact tendsto_pi_nhds.mpr fun U =>
    hr U (bump x) (bump y) (bump_concentrates x) (bump_concentrates y)

theorem continuous_moment (h : ∀ U, Sample ν S z (F U) Δ U) (p n : List RealTest) :
    Continuous (fun U => moment (F U) p n) :=
  continuous_moment_on (fun U => (h U).snapshot) p n

theorem continuous_repeated (h : ∀ U, Sample ν S z (F U) Δ U) (k : ℕ) (f g : RealTest) :
    Continuous (fun U => repeated (F U) k f g) :=
  continuous_repeated_on (fun U => (h U).snapshot) k f g

theorem measurable_reading (h : ∀ U, Sample ν S z (F U) Δ U) (k : ℕ) {x y : Point 2}
    (hr : ∀ U, RepeatLimit (F U) k x y (reading (F U) k x y)) :
    @Measurable Tail ℝ (borel Tail) _ (fun U => reading (F U) k x y) :=
  measurable_reading_on (fun U => (h U).snapshot) k hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
