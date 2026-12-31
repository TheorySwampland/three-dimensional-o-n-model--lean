module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bow

/-! Four auxiliary lists suffice for each comparison at a fixed angular resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Bow (Requires)

theorem four_listed (A B C D : ℝ × ℝ → Set ℂ) :
    Requires (fun t => Bow.Listed t A ∧ Bow.Listed t B ∧ Bow.Listed t C ∧ Bow.Listed t D) :=
  (Requires.listed A).and ((Requires.listed B).and ((Requires.listed C).and (Requires.listed D)))

theorem requires_link (h : ℝ) (j : ℕ) : Requires (fun t => LinkListed t h j) := by
  unfold LinkListed
  exact four_listed _ _ _ _

theorem requires_end (h : ℝ) (k i : ℕ) : Requires (fun t => EndListed t h k i) := by
  unfold EndListed
  exact four_listed _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
