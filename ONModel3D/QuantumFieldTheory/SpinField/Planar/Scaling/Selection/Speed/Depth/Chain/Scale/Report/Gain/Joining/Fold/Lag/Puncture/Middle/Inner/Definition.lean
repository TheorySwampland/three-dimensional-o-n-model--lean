module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.WindowCost

/-! Moments of one reduced ring. Its normalization uses the original two-point reference multiplied by the allotted change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner

open Critical Finset Reference TreeJet WordJet PowerSeries
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (shell thickness Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (K : Channel (width m) A) (g j : ℕ)

def height [MeasurableSpace A] (mark : Fin 2 → A → ℝ) (p : List Signal.Mark) (q : Letters A) (i : Index p)
    (σ W : ℝ) :=
  exp (σ*W) * Real.sqrt
    (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark p q i)

local notation "Y" => shell m g (thickness 4 j)

variable (U : ℤ → Expansion ℕ A X) (s : ℕ)

def mass (a : Signal.Mark) (o : Survey.Output Y [a] A (Middle.only a)) :=
  Profile.base (Profile.test U s (-(j:ℤ)) (Survey.singleDraw K Y [a] (Middle.only a) o))

def tilt (a : Signal.Mark) (x : X) (o : Survey.Output Y [a] A (Middle.only a)) :=
  Profile.unitSeries (Profile.test U s (-(j:ℤ)) (Survey.singleDraw K Y [a] (Middle.only a) o)) x

def numerator (mark : Fin 2 → A → ℝ) (a : Signal.Mark) (x : X) (H : ℝ)
    (o : Survey.Output Y [a] A (Middle.only a)) :=
  C ((mass K g j U s a o * H)⁻¹) * Profile.test U s (-(j:ℤ)) (fun y =>
    Survey.singleDraw K Y [a] (Middle.only a) o y * Survey.marker K Y mark [a] (Middle.only a) y) x

structure Cost (K : Channel (width m) A) (g j k n : ℕ) (U : ℤ → Expansion ℕ A X) (s : ℕ)
    (mark : Fin 2 → A → ℝ) (a : Signal.Mark) (x : X) (H R : ℝ) : Prop where
  positive : 0 < H
  numerator : (∑ o, mass K g j U s a o *
    testNorm k 1 (Inner.numerator K g j U s mark a x H o)^(2*n)) ≤ R^(5*(2*n)+2)
  tilt : (∑ o, mass K g j U s a o *
    (1+testNorm k 1 (Inner.tilt K g j U s a x o))^(k*(2*n))) ≤ R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner
end
