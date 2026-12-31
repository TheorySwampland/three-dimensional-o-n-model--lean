module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Setup

/-! The stationary graph and signed law solve exactly the directional
recurrences after one step of the same neutral dynamics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Letter.Packet.Field.Low (Setup)
open Letter
open MvPowerSeries
variable {v} {r : ℕ} (s : Setup v r)
    {a : Fin r → MvPowerSeries Unit ℝ} {T : Kernel v}


def evolve (a : Fin r → MvPowerSeries Unit ℝ) := subst a ∘ Letter.step s.dynamics.F

def potential (a : Fin r → MvPowerSeries Unit ℝ) : Potential v := pull a s.dynamics.W

def law (a : Fin r → MvPowerSeries Unit ℝ) : Law v := pull a s.dynamics.Q

theorem centered (ha : ∀ i, constantCoeff (a i) = 0) (i) :
    constantCoeff (evolve s a i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (Letter.step_zero s.dynamics.graph.zero i)

theorem initial_potential (a : Fin r → MvPowerSeries Unit ℝ) :
    term 0 (potential s a) = 0 :=
  (pull_initial ..).trans s.dynamics.graph.origin

theorem initial_law (a : Fin r → MvPowerSeries Unit ℝ) :
    term 0 (law s a) = average v.fixed :=
  (pull_initial ..).trans s.dynamics.law.initial

theorem state_read (ha : ∀ i, constantCoeff (a i) = 0) (i : Fin r) :
    evaluate (s.reading i).column (potential s a) = a i := by
  rw [potential,evaluate_pull ha,show evaluate (s.reading i).column s.dynamics.W = X i
    from s.dynamics.graph.normal i,subst_X (hasSubst_of_constantCoeff_zero ha)]

theorem state_mass (ha : ∀ i, constantCoeff (a i) = 0) :
    evaluate (Dual.eval ℝ (Test v) (unitTest v.estimates)) (law s a) = 1 := by
  rw [law,evaluate_pull ha,← Center.reading_embed,s.dynamics.law.normalized,
    ← substAlgHom_apply (hasSubst_of_constantCoeff_zero ha),map_one]

theorem stationary : Center.Test.Predicts v.estimates s.dynamics.T :=
  fun x hx => (s.dynamics.posterior x hx).approaches

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem evolve_potential (ha : ∀ i, constantCoeff (a i) = 0)
    (hT : Center.Test.Predicts v.estimates T) :
    advance v T (potential s a) = potential s (evolve s a) := by
  have hw : term 0 (linear (v.U.I v.fixed) s.dynamics.W) = 0 := by
    rw [term_linear,s.dynamics.graph.origin,map_zero]
  have h := congrArg (pull a) s.dynamics.graph.equation
  rw [pull_change ha (Letter.step_zero s.dynamics.graph.zero),Center.Test.motion,
    pull_linear,pull_lift ha (pull_constant a (integrated (stationary s) hT ha hw)),
    pull_linear,pull_linear] at h
  exact h

theorem evolve_law (ha : ∀ i, constantCoeff (a i) = 0)
    (hT : Center.Test.Predicts v.estimates T) :
    prior v T (potential s a) (law s (evolve s a)) = law s a := by
  have hw : term 0 (linear (v.U.I v.fixed) s.dynamics.W) = 0 := by
    rw [term_linear,s.dynamics.graph.origin,map_zero]
  have h := congrArg (pull a) s.dynamics.law.fixed
  rw [Center.propagate,pull_dual ha (kernel (stationary s) hT ha hw),pull_linear,
    pull_change ha (Letter.step_zero s.dynamics.graph.zero)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
