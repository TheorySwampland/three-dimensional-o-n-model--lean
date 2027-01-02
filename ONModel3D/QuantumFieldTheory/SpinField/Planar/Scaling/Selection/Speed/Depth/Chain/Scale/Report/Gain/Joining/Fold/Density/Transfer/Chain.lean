module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Weight

/-! The row derivative and the sum over physical sites both use a single right factor of the parameter change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

open Reference Finset PowerSeries WordJet
open Selection.Path Selection.Path.Series
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {X I A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype A]
    (b : Module.Basis I ℝ X) {R : FormalMultilinearSeries ℝ X X}
    {p : X → Direction}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

theorem pull_subtract (R : FormalMultilinearSeries ℝ X X) (f g : I → X → Direction) (x y : X) :
    Lag.pull b R (fun i z => f i z - g i z) x y =
      Lag.pull b R f x y - Lag.pull b R g x y := by
  rw [Lag.pull,Lag.pull,Lag.pull,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  exact congrArg (· * _) (Lag.Panel.replace_sub R (f i) (g i) x)

theorem through_sum (hR : R 0 = 0) (W : Finset Site) (f : Site → I → X → Direction)
    (hf : ∀ c i, Arm.Graded (f c i)) (x y : X) :
    Lag.pull b R (fun i z => ∑ c ∈ W, f c i z) x y =
      ∑ c ∈ W, Lag.pull b R (f c) x y := by
  change (∑ i, Lag.replace R (fun z => ∑ c ∈ W, f c i z) x *
    Profile.ray (Lag.component b R i y) x) = _
  have he (i : I) := Lag.replace_sum (s := W) (f := fun c => f c i) hR (fun c _ => hf c i) x
  simp_rw [he,sum_mul]
  rw [sum_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
