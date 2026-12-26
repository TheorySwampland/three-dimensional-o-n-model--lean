module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The stationary layer law and the joint distribution of two layers a positive number of time steps apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

def vacuum (N L : ℕ+) (β : ℝ) : Wave N L :=
  (Vacuum.positive_invariant (Vacuum.vacuum N L β)).choose

def wave (N L : ℕ+) (β : ℝ) : C(Layer N L, ℝ) :=
  ⟨fun s => ‖vacuum N L β s‖ / ‖Vacuum.lift (vacuum N L β)‖,
    (vacuum N L β).continuous.norm.div_const _⟩

def law (N L : ℕ+) (β : ℝ) : Measure (Layer N L) :=
  (Vacuum.law N L).withDensity (fun s => ENNReal.ofReal (wave N L β s ^ 2))

def P (N L : ℕ+) (β : ℝ) (m : ℕ) (x y : Layer N L) : ℝ :=
  (Spectral.power N L β m (x, y)).re /
    (Vacuum.lead N L β ^ m * wave N L β x * wave N L β y)

def pair (N L : ℕ+) (β : ℝ) (m : ℕ) : Measure (Layer N L × Layer N L) :=
  ((law N L β).prod (law N L β)).withDensity
    (fun z => ENNReal.ofReal (P N L β m z.1 z.2))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
