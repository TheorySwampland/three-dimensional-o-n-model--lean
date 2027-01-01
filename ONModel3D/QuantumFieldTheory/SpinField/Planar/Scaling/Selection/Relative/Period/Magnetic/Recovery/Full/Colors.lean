module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background

/-! Normalized marks inherit the two-color projection on every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Group3 bits)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ}
    (ρ : Group3 →* Equiv.Perm A)

theorem fixed_colors (U : Values n (A × Tag.Bits → Mass F u))
    (h : ∀ j, Initial.Orbit.project (bits ρ) (U j) = U j)
    (r : ℝ) (j : Index n) :
    Mark.Orbit.project (fun c =>
      (∑ a, (r * Tag.mark c a) • Local.letter U a) j) =
      fun c => (∑ a, (r * Tag.mark c a) • Local.letter U a) j := by
  have he : (fun c => (∑ a, (r * Tag.mark c a) • Local.letter U a) j) =
      r • Report.colors Tag.mark (U j) := by
    funext c
    simp only [Finset.sum_apply,Pi.smul_apply,Local.letter,Report.colors_apply,smul_sum,smul_smul]
  rw [he,map_smul,← Initial.Orbit.colors_project ρ,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
