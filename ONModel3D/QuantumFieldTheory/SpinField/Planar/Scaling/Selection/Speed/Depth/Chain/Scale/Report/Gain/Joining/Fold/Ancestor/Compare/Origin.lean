module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Omitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projects
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The estimate at the zero neighbor is the same centered coefficient needed for the original unshifted ancestor test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open StatisticalMechanics (move moveIndex)
open Chain.Scale.Report.Gain.Carrier.Balance (table_crop crop)
open Reference
open Meet.Taylor (table)
open Word.Survey (Sheet innerSheet)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} {v : Site} {N k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)

open Chain.Scale.Report.Gain.Carrier.Tier (move_zero)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem relative_congr {T : Finset Site} (q : Letters A) (h : S = T)
    (y : ↥S → A) (z : ↥T → A)
    (h' : ∀ i : ↥S, y i = z ⟨i.val,h ▸ i.property⟩) :
    relative q U s x S y = relative q U s x T z := by
  subst T
  exact congrArg (relative q U s x S) (funext h')

omit [Fintype A] [MeasurableSingletonClass A] in
theorem at_origin (q : Letters A) (S : Finset Site) :
    translated q U s x 0 S = relative q U s x S := by
  funext y
  apply relative_congr U s x q (move_zero S)
  intro i
  apply congrArg y
  apply Subtype.ext
  have he := congrArg Subtype.val ((moveIndex 0 S).apply_symm_apply i)
  change (0:Site) + ((moveIndex 0 S).symm i).val = i.val at he
  simpa only [zero_add] using he

theorem original_tests (hq : ∀ S y, 0 < entries q S y)
    {P : ↥(box N) → Sheet N A → Direction} {δ : ℝ}
    (h : ∀ j ≤ k, Settles q hq U s j x 0 N (Shield.density univ P) δ) :
    CenteredTests q U s x k N δ P := by
  intro j hj f hf
  have hh := h j hj f hf
  dsimp only at hh
  rw [at_origin] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
