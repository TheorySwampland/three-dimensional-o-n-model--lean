module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Chain

/-! The spatial sum and the directional derivative use the same parameter series. Take their difference before estimating its coefficients. -/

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

set_option maxHeartbeats 1100000 in
theorem residual (h : Lag.Panel.Same R U V s j) (hR : R 0 = 0)
    (hv : ∀ i a, Arm.Graded (fun z => v i z a)) (W : Finset Site) (x y : X) :
    Density.error U s j (pulled b R v) x y W f =
      Lag.pull b R (fun i z => Density.error V s j (fun z _ => v i z) z (b i) W f) x y := by
  let p := Profile.test V s (-(j:ℤ)) f
  let g (c : Site) (i : I) (z : X) := hole V s j (fun z _ => v i z) z (b i) c f
  have hg (c : Site) (i : I) : Arm.Graded (g c i) :=
    hole_graded V s j _ (b i) (hv i) c f
  have hp : Arm.Graded p := Profile.test_graded V s (-(j:ℤ)) f
  simp_rw [Density.error_apply]
  rw [← h.test hR,tangent_parameter b hp hR]
  refine Eq.trans ?_ (pull_subtract b R (fun i z => tangent p z (b i))
    (fun i z => ∑ c ∈ W, g c i z) x y).symm
  rw [through_sum b hR W g hg]
  exact congrArg (_ - ·) (sum_congr rfl fun c _ => (single_site b v f h hR hv c x y).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
