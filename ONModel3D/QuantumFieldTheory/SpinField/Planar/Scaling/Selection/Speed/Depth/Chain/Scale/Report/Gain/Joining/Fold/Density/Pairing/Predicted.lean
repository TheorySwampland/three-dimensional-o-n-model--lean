module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the original interior reading to the terminal ring against a given exterior experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open TreeJet WordJet
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {S : Finset Site} {D : Set Site}
    {V : Model (↥S → X)} {T : Kernel (↥S → X) I}
    {U : Kernel (↥S → X) J}
    {a : J → Direction}
    {k : ℕ} {r δ η F G A B e : ℝ} {f g : I → Direction}
    {M N : (↥S → X) → Direction}

theorem tested (h : Prediction V k r D T M f F e) (hl : Located U Dᶜ)
    (ha : 0 ≤ A) (hu : ∀ i, testNorm k r (a i) ≤ A) :
    testNorm k r (V.law (report U a * M) - reading V (report U a) T f) ≤ A*e := by
  rw [reading_apply,mul_comm (report U a),mul_comm (report U a),mul_comm A]
  exact h.link.test disjoint_compl_right (hl.guard a ha hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
