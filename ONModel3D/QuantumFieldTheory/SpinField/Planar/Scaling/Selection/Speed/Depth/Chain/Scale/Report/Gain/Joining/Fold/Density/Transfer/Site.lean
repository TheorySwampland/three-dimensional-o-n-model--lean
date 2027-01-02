module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Pair

/-! Transport a single translated insertion, including sites whose support overlaps the cylinder. -/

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
variable (v : I → X → (↥(box (j^2)) → A) → Direction)
    (f : (↥S → A) → ℝ)

def pulled (b : Module.Basis I ℝ X) (R : FormalMultilinearSeries ℝ X X)
    (v : I → X → (↥(box (j^2)) → A) → Direction) (x y : X) (a : ↥(box (j^2)) → A) :=
  Lag.pull b R (fun i z => v i z a) x y

theorem single_site (h : Lag.Panel.Same R U V s j) (hR : R 0 = 0)
    (hv : ∀ i a, Arm.Graded (fun z => v i z a)) (c : Site) (x y : X) :
    Lag.pull b R (fun i z => hole V s j (fun z _ => v i z) z (b i) c f) x y =
      hole U s j (pulled b R v) x y c f :=
  pull_pair b h hR (fun i z => translated c (v i z))
    (fun i _ => hv i _) (probe (j := j) c f) x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
