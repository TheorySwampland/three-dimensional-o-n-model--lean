module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Leg

/-! The directional derivative of an ordinary magnetic word uses a single linear response on the original measurement panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

variable {A : Type} (T : Profile.Panel A) (g : T.Test → X → Direction)

def pulse (x : X) (h : T.Test → Direction) : Direction :=
  ∑ o ∈ T.atoms, (h (T.joint o) * ∏ i ∈ T.legs, T.leg g o i x +
    g (T.joint o) x * ∑ i ∈ T.legs, leg T g x h o i * ∏ j ∈ T.legs.erase i, T.leg g o j x)

theorem tangent_series (hg : ∀ f, Graded (g f)) (x y : X) :
    tangent (T.series g) x y = pulse T g x (fun f => tangent (g f) x y) := by
  have hu (o) (i) (_ : i ∈ T.legs) := T.graded_leg g hg o i
  unfold Profile.Panel.series
  rw [tangent_sum (fun o _ => (hg (T.joint o)).mul (Graded.prod (hu o)))]
  refine sum_congr rfl fun o _ => ?_
  rw [tangent_mul (hg _) (Graded.prod (hu o)),tangent_prod (hu o)]
  simp only [tangent_leg T g hg]

theorem response (hg : ∀ f, Graded (g f)) (n : ℕ) (x y : X) :
    fderiv ℝ (fun z => coeff (n+1) (T.series g z)) x y =
      coeff n (pulse T g x (fun f => tangent (g f) x y)) := by
  rw [← tangent_series T g hg,tangent_coeff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
