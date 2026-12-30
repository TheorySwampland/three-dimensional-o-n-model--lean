module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Fixed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! For a stationary center potential the connected pairings are
the increments of the signed law. Their sum in time returns exactly
the first coefficient of the tested word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert cubes project)
open Meet.Reading.Orbit (step source)
open Meet.Restart.Layer (translate unitTest shiftMap average)
open Recovery.Letter (Word)
open Critical Letter.Packet.Field
open Reference.Action.Series (term)
open Letter.Center (differential differential_apply)
open Letter.Center.Test (orbit orbit_zero orbit_succ summable_size)
open scoped Classical RealInnerProductSpace Topology
open Predict (stationary reading)
open ContinuousLinearMap (adjoint)
open Meet.Reading.Orbit.Insertion (finiteWeights)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r N : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r) (z : Fin r → ℝ)

theorem connected (x : LocalTest.regular v.fixed) :
    HasSum (fun u : Site =>
      ⟪x.val,translate v.homogeneous u (s.potential z).val⟫ -
        ⟪step v.fixed x.val,step v.fixed (translate v.homogeneous u (s.potential z).val)⟫)
      (differential s.dynamics.Q z x -
        differential s.dynamics.Q z (LocalTest.reverse v.estimates x)) := by
  let h := fun d => term d s.dynamics.potential
  have ht : LocalTest.Approaches (finiteWeights v.estimates h s.dynamics.initial)
      cubes.box (s.dynamics.T s.dynamics.potential) :=
    (s.dynamics.posterior _ s.dynamics.initial).approaches
  have he := Letter.Packet.Susceptibility.combined v.screen v.homogeneous ht z x
  have hv (i : Fin r) := s.dynamics.law.first s.dynamics.graph.zero s.dynamics.graph.flat i x
  change ∀ i : Fin r, term (Finsupp.single i 1) s.dynamics.Q x -
      term (Finsupp.single i 1) s.dynamics.Q ((s.dynamics.T s.dynamics.potential) 0 x) =
      average v.fixed (s.dynamics.T s.dynamics.potential (Finsupp.single i 1) x) at hv
  simp only [ht.start] at hv
  rw [differential_apply,differential_apply,← sum_sub_distrib]
  simp_rw [← mul_sub,hv]
  exact he

def test (v : Model Q Δ m A) (x : Word A N) : LocalTest.regular v.fixed :=
  (LocalTest.label (hk := v.fixed)).mark (box N) x (unitTest v.estimates)

theorem test_val (x : Word A N) :
    (test v x).val = (Hilbert.tests v.q).expand (box N) (point x) := by
  rw [test,unitTest,LocalTest.label_one v.estimates]
  simp [Meet.Reading.Tests.expand,point,ite_smul]

theorem spatial (x : Word A N) (j : ℕ) :
    HasSum (fun u : Site =>
      ⟪stationary v.fixed (point x) j,translate v.homogeneous u (s.potential z).val⟫)
      (differential s.dynamics.Q z (predict (v := v) (test v x) j) -
        differential s.dynamics.Q z (predict (v := v) (test v x) (j+1))) := by
  rw [predict_step]
  refine (connected s z (predict (v := v) (test v x) j)).congr_fun fun u => ?_
  rw [predict_val,test_val,stationary,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    pow_succ',mul_apply_eq_comp]

theorem time (x : Word A N) :
    HasSum (fun j => reading v.fixed v.homogeneous (point x) j (s.potential z).val)
      (∑ i, z i * MvPowerSeries.coeff (Finsupp.single i 1)
        (Letter.Center.Test.words v.estimates s.dynamics.Q ⟨box N,x⟩)) := by
  have hh := (telescope s z (test v x)).congr_fun fun j => (spatial s z x j).tsum_eq
  simpa only [Predict.reading,differential_apply,test,Letter.Center.Test.words,Letter.Center.reading,
    Reference.Action.Series.value_embed] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent
end
