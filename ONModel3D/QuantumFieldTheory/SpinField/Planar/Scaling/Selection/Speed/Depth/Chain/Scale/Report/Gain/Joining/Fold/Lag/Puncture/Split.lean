module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Response
import Mathlib.Tactic.Ring

/-! Extract the response of the reference pair from each formal leg before summing over spatial positions. Its coefficient multiplies the whole unperturbed measured word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Finset Reference PowerSeries WordJet Fold.Density
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X]
    (T : Profile.Panel A)
    (g : T.Test → X → Direction) (x : X) (h : T.Test → Direction)

def vary (o : T.Ω) (i : T.I) :=
  (Profile.unitSeries (g (T.marginal o i)) x *
    referenceRoot (Profile.unitSeries (g (T.pair i)) x))⁻¹ *
    (C (T.scale g o i) * h (T.marked o i)) -
  T.leg g o i x * logChange (g (T.marginal o i)) x (h (T.marginal o i))

def raw :=
  ∑ o ∈ T.atoms, (h (T.joint o) * ∏ i ∈ T.legs, T.leg g o i x +
    g (T.joint o) x * ∑ i ∈ T.legs, vary T g x h o i * ∏ j ∈ T.legs.erase i, T.leg g o j x)

def axis (i : T.I) :=
  logChange (g (T.pair i)) x (h (T.pair i))

theorem vary_leg (o : T.Ω) (i : T.I) :
    Density.leg T g x h o i = vary T g x h o i -
      C (1/2:ℝ)*T.leg g o i x * axis T g x h i := by
  unfold Density.leg vary axis
  ring

theorem split :
    pulse T g x h = raw T g x h - C (1/2:ℝ)*T.series g x * ∑ i ∈ T.legs, axis T g x h i := by
  rw [pulse,raw,Profile.Panel.series,Finset.mul_sum (s := T.atoms),Finset.sum_mul,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [add_sub_assoc,add_right_inj,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [vary_leg,← mul_prod_erase _ (fun t => T.leg g o t x) hi]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
