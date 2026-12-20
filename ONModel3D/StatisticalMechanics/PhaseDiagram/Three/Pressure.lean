module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Concavity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Field
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Marks
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! The marked pressure on the sphere in three dimensions, continuity/small.md,
lines 7–21. Uniform height and the azimuthal angle give the product spin law.
The normalization of the finite Gibbs law subtracts a constant in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Three

open QuantumFieldTheory.SpinField.Critical.Charge
open Needle Multi

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem alongSpin_preserving (T : Type) [Fintype T] (h : i ≠ j) (a : Residual i j)
    [Subsingleton (Residual i j)] :
    MeasurePreserving (alongSpin h (fun _ : T => axisChord a))
      (productLaw (fun _ => flat)) (spinProduct N T) := by
  have hc : MeasurePreserving (chordSpin h (axisChord a)) (rotorLaw flat) (sphereLaw N) := by
    rw [rotorLaw, lineLaw_flat]
    exact (joinSpin_preserving h).comp
      ((axisChord_preserving a).prod (MeasurePreserving.id XY.uniform))
  exact measurePreserving_pi (fun _ : T => rotorLaw flat) (fun _ => sphereLaw N)
    (f := fun _ => chordSpin h (axisChord a)) (fun _ => hc)

theorem squareField (hN : N.val = 3) (hβ : 0 ≤ β) (h : i ≠ j) (a : Residual i j) :
    SquareField β i a.val := by
  let := residual_subsingleton hN h
  intro T _ _ π W hc hq s hs
  have hp := alongSpin_preserving T h a
  have hg := (concaveOn_rotor (graph hβ π a) W hc hq s hs).sub
    (convexOn_const (Real.log (torusPartition N β π)) (convex_Ioi _))
  convert hg using 1
  funext t
  let F (η : T → Spin N) := ∑ k, ((s * Real.sqrt t) * (η k).val i + W k ((η k).val a.val))
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun k _ => Continuous.add ?_ ((hc k).comp ?_)
    · fun_prop
    · fun_prop
  have he := integral_exp_pos
    (hF.rexp.integrable_of_hasCompactSupport (μ := (torusLaw N β π).toMeasure) (.of_compactSpace _))
  rw [integral_torusLaw] at he
  have hz := torusPartition_pos N β π
  have ha := (div_pos_iff_of_pos_right hz).mp he
  change Length.logTilt _ F = _
  rw [Length.logTilt, integral_torusLaw, Real.log_div ha.ne' hz.ne', ← hp.map_eq,
    integral_map (f := fun η => Real.exp (F η) * torusWeight β π η) hp.measurable.aemeasurable
      (hF.rexp.mul (continuous_torusWeight N β π)).aestronglyMeasurable]
  simp only [Pi.sub_apply, F, field_along h hβ π a W s t]

end Three

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
