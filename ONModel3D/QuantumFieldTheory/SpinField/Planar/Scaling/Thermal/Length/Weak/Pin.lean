module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative

/-! The relative angle to a wired root is the zero-angle pinned
coordinate. This works for any exterior graph, including graphs
with previously wired vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open LayerBridge.Twist (pinned fixAngles continuous_fixAngles)
open Susceptibility.Average.Rotor (relative integral_relative)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot fixed)

variable {V E : Type} [DecidableEq V] [Fintype E] (g : NonGaussian.Bridge.Graph V E) (A : Finset V)

omit [Fintype E] in
private theorem at_vertex (z : Option V → Circle) (x : V) :
    fixAngles A 1 (relative V z) x = z (oneRoot A x) / z none := by
  by_cases h : x ∈ A <;> simp [fixAngles, oneRoot, h, relative]

private theorem relative_weight (z : Option V → Circle) :
    XY.angleWeight (identify g (oneRoot A)).charge g.coupling 1 z =
      XY.angleWeight g.charge g.coupling 1 (fixAngles A 1 (relative V z)) := by
  have he (e : E) : (identify g (oneRoot A)).charge e z =
      g.charge e (fixAngles A 1 (relative V z)) := by
    let f := fixAngles A 1 (relative V z)
    change z (oneRoot A (g.left e)) / z (oneRoot A (g.right e)) =
      f (g.left e) / f (g.right e)
    unfold f
    rw [at_vertex, at_vertex, div_div_div_cancel_right]
  simp only [XY.angleWeight, he]

theorem response_eq_fixed [Fintype V] (x : V) :
    response (identify g (oneRoot A)) 1 (oneRoot A x) none = fixed g x A := by
  let H := XY.angleWeight g.charge g.coupling 1
  let fix := fixAngles A (1 : V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) :=
    (XY.continuous_angleWeight _ _ _).comp hf
  have ha : Continuous fun z => XY.re (fix z x) * H (fix z) :=
    (XY.continuous_re.comp ((continuous_apply x).comp hf)).mul hw
  have he (z : Option V → Circle) :
      (XY.evaluation (oneRoot A x) / XY.evaluation none : XY.Charge (Option V)) z =
        fix (relative V z) x := (at_vertex A z x).symm
  rw [response_one, XY.fourier, XY.coefficient, XY.partition, fixed, pinned, pinned]
  simp only [show (identify g (oneRoot A)).coupling = g.coupling from rfl, relative_weight, he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

variable {β : ℝ} {s N : ℕ}

theorem oneEnd_eq_fixed (hb : 0 ≤ β) (s : ℕ) {x : Site} (hx : x ∈ box N) :
    Wire.oneEnd hb s N x = fixed (freeGraph hb (box N)) ⟨x,hx⟩ (right s N) := by
  rw [Wire.oneEnd, dite_eq_left hx, right_eq]
  exact response_eq_fixed _ _ _

theorem twoEnds_eq_fixed (hb : 0 ≤ β) (hs : 1 ≤ s) (N : ℕ) :
    Wire.twoEnds hb s N =
      fixed (identify (freeGraph hb (box N)) (Wire.right s N)) none ((left s N).image some) := by
  have he : oneRoot ((left s N).image some) none = some none := by simp [oneRoot]
  rw [Wire.twoEnds, both_comp hs, response_comm, ← response_eq_fixed, he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
