module

public import UniqueCFT.Entropy.Repair.Shoulder
public import UniqueCFT.Entropy.Loop.Fillet.Core

/-! Boundary pressure at a specified horizontal coordinate of a graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open UniqueCFT.Entropy.Sweep
open Shoulder.Fillet

def observe (S : Finset Site → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  TwoSided.pressure S {z : ℂ | z.im < f z.re} (Complex.mk x (f x))

theorem flux_eq_observe (S : Finset Site → ℝ) (f V : ℝ → ℝ → ℝ) (t x : ℝ) :
    flux S f V t x = V t x * observe S (f t) x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
