module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Square

/-! Replace a clipped product under a second simultaneous reading. Its error uses the same original marginal, with no dependence on the number of outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Real
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω I} {P : Kernel Ω J}
    {f : I → Direction} {g : J → Direction} {B ε H L M : ℝ} {k j n : ℕ}

theorem pairing (hB : 1 ≤ B) (hε : 0 < ε)
    (hf : ∑ o, Q.charge T o * testNorm k 1 (f o)^(2+Crop.extra M ε 2) ≤
      (exp (ε/2*j)*B^n)^(2+Crop.extra M ε 2))
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hp : Q.price (T.join P) k 2 ≤ L^2)
    (hg : ∀ x, testNorm k 1 (g x) ≤ H) :
    testNorm k 1 (Q.law (report T f * report P g) -
      Q.law (report T (fun o => Crop.cut B ε k j n (f o)) * report P g)) ≤
      L * H * charge B (-M) j n := by
  rw [recorded,recorded]
  exact Crop.pair (q := Q.charge (T.join P)) (f := fun z => f z.1)
    (g := fun z => Q.tilt (T.join P) z * g z.2) hB hε (fun _ _ => Q.charge_nonneg ..) M
    ((marginal Q T P (fun i => testNorm k 1 (f i)^(2+Crop.extra M ε 2))).trans_le hf)
    (mul_nonneg hL hH) (square hp hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
