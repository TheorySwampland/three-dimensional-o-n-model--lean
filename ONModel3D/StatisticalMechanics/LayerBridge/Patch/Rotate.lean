module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! Apply one common phase to all spins in the selected plane,
os/vector/patch.md, lines 16 and 56, and bridge.md, line 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (coord spinProj assemble joinSpin)

variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

def turn (hij : i ≠ j) (a : Circle) (σ : SpinConfiguration N) : SpinConfiguration N :=
  rotateConfig (planeRotation hij (-(a : ℂ).arg)) σ

private theorem rotate_val (hij : i ≠ j) (a : Circle) (s : Spin N) :
    (rotateSpin (planeRotation hij (-(a : ℂ).arg)) s).val =
      assemble i j (spinProj i j s).val ((a : ℂ) * coord i j s) := by
  let t := rotateSpin (planeRotation hij (-(a : ℂ).arg)) s
  have hp : spinProj i j t = spinProj i j s := by
    apply Subtype.ext
    ext k
    exact AngularCharge.planeRotation_other hij _ s.val k.property.1 k.property.2
  have hc : coord i j t = (a : ℂ) * coord i j s := by
    dsimp only [t]
    rw [AngularCharge.coord_rotation, neg_neg, ← Circle.coe_exp, Circle.exp_arg]
  rw [← hp, ← hc]
  exact (Charge.assemble_transverse_planar i j t.val).symm

theorem continuous_turn (hij : i ≠ j) :
    Continuous (fun p : Circle × SpinConfiguration N => turn hij p.1 p.2) := by
  apply continuous_pi
  intro x
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Circle × SpinConfiguration N =>
    (rotateSpin (planeRotation hij (-(p.1 : ℂ).arg)) (p.2 x)).val)
  simp only [rotate_val]
  have hs : Continuous (fun p : Circle × SpinConfiguration N => p.2 x) :=
    (continuous_apply x).comp continuous_snd
  have ha : Continuous (fun p : Circle × SpinConfiguration N => (p.1 : ℂ)) :=
    continuous_subtypeVal.comp continuous_fst
  exact (Charge.continuous_assemble hij).comp
    ((continuous_subtypeVal.comp ((Charge.continuous_spinProj i j).comp hs)).prodMk
      (ha.mul ((Charge.continuous_coord i j).comp hs)))

theorem turn_site (hij : i ≠ j) (a : Circle) {σ τ : SpinConfiguration N} {x : Site}
    (he : σ x = τ x) : turn hij a σ x = turn hij a τ x :=
  congrArg (rotateSpin (planeRotation hij (-(a : ℂ).arg))) he

theorem integral_turn (hij : i ≠ j) (ho : IsIsotropic μ) (a : Circle)
    (H : C(SpinConfiguration N, ℝ)) :
    (∫ σ, H (turn hij a σ) ∂μ.toMeasure) = ∫ σ, H σ ∂μ.toMeasure := by
  let R := planeRotation hij (-(a : ℂ).arg)
  have he : μ.toMeasure.map (rotateConfig R) = μ.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (ho R)
  change (∫ σ, H (rotateConfig R σ) ∂μ.toMeasure) = _
  rw [← integral_map (rotateConfig R).measurable.aemeasurable
    H.continuous.aestronglyMeasurable, he]

theorem turn_spin (hij : i ≠ j) (a : Circle) (u : Charge.Disc i j) (z : Circle) :
    rotateSpin (planeRotation hij (-(a : ℂ).arg)) (joinSpin hij (u,z)) =
      joinSpin hij (u,a*z) := by
  apply Subtype.ext
  rw [rotate_val, Charge.spinProj_joinSpin, Charge.coord_joinSpin, mul_left_comm, ← Circle.coe_mul]
  rfl

theorem turn_join (hij : i ≠ j) (a : Circle) (U : Activation.Record i j) (z : Site → Circle) :
    turn hij a (fun x => joinSpin hij (U x,z x)) = fun x => joinSpin hij (U x,a*z x) :=
  funext fun x => turn_spin hij a (U x) (z x)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
