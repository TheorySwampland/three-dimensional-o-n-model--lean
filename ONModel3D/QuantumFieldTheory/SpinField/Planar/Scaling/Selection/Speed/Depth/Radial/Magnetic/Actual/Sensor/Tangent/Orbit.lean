module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Total
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The differential of the stationary law vanishes on constants.
Along each iterated detector test it is summable by the regular
orbit estimate. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r N : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r) (z : Fin r → ℝ)

def predict (x : LocalTest.regular v.fixed) (j : ℕ) : LocalTest.regular v.fixed :=
  orbit v.estimates x j + average v.fixed x • unitTest v.estimates

theorem predict_zero (x : LocalTest.regular v.fixed) : predict (v := v) x 0 = x := by
  rw [predict,orbit_zero,sub_add_cancel]

theorem predict_step (x : LocalTest.regular v.fixed) (j : ℕ) :
    predict (v := v) x (j+1) = LocalTest.reverse v.estimates (predict (v := v) x j) := by
  rw [predict,predict,orbit_succ,map_add,map_smul,Meet.Restart.Layer.reverse_unit]

theorem predict_val (x : LocalTest.regular v.fixed) (j : ℕ) :
    (predict (v := v) x j).val = (step v.fixed ^ j) x.val := by
  rw [predict,Submodule.coe_add,Submodule.coe_smul_of_tower]
  change (step v.fixed ^ j) x.val - average v.fixed x • (unitTest v.estimates).val + _ = _
  rw [sub_add_cancel]

theorem tangent_sum (x : LocalTest.regular v.fixed) :
    Summable fun j => differential s.dynamics.Q z (predict (v := v) x j) := by
  have h (i : Fin r) : Summable fun j =>
      z i * term (Finsupp.single i 1) s.dynamics.Q (predict (v := v) x j) := by
    obtain ⟨a,b,hb,C,_,hc⟩ := Letter.Period.Local.Control.coefficient s (Finsupp.single i 1)
    have ht : Summable fun j => term (Finsupp.single i 1) s.dynamics.Q (orbit v.estimates x j) :=
      Summable.of_norm_bounded ((summable_size v.estimates x a b hb).mul_left C)
        (fun _ => hc _)
    simp only [predict,map_add,map_smul,s.dynamics.law.first_unit,smul_zero,add_zero]
    exact ht.mul_left _
  simp_rw [differential_apply]
  exact summable_sum fun i _ => h i

theorem telescope (x : LocalTest.regular v.fixed) :
    HasSum (fun j => differential s.dynamics.Q z (predict (v := v) x j) -
      differential s.dynamics.Q z (predict (v := v) x (j+1))) (differential s.dynamics.Q z x) := by
  have h := tangent_sum s z x
  have he := h.hasSum.sub ((summable_nat_add_iff 1).mpr h).hasSum
  have ht := h.tsum_eq_zero_add
  rw [ht,add_sub_cancel_right,predict_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent
end
