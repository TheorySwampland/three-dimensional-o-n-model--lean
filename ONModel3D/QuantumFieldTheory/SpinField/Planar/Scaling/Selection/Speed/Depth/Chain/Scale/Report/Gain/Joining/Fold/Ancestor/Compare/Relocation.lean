module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reset the origin of a translated record. The density keeps its true denominator on the translated table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open StatisticalMechanics (moveIndex)
open Chain.Scale.Report.Gain.Carrier.Balance (table_crop crop)
open Reference
open Meet.Taylor (table)
open Word.Survey (Sheet innerSheet)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} {v : Site} {N k : ℕ}

def relocate (v : Site) (S : Finset Site) (y : ↥S → A) : ↥(StatisticalMechanics.move v S) → A :=
  y ∘ (moveIndex v S).symm

omit [Fintype A] in
theorem relocate_crop (v : Site) (S : Finset Site) (y : ↥(StatisticalMechanics.move v S) → A) :
    relocate v S (crop (z := v) (W := S) Subset.rfl y) = y := by
  funext i
  exact congrArg y ((moveIndex v S).apply_symm_apply i)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)

theorem relocate_mean (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (v : Site) (S : Finset Site) (g : (↥(StatisticalMechanics.move v S) → A) → ℝ) :
    (table q hq S).mean (g ∘ relocate v S) = (table q hq (StatisticalMechanics.move v S)).mean g := by
  rw [← (table_crop hq hh (z := v) (W := S) (V := StatisticalMechanics.move v S) Subset.rfl).mean]
  simp only [Function.comp_apply,relocate_crop]

def translated (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (v : Site) (S : Finset Site) : (↥S → A) → Direction :=
  relative q U s x (StatisticalMechanics.move v S) ∘ relocate v S

theorem translated_test (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (v : Site) (S : Finset Site) (f : (↥S → A) → ℝ) (g : Direction → ℝ) :
    (table q hq S).mean (fun y => f y * g (translated q U s x v S y)) =
      (table q hq (StatisticalMechanics.move v S)).mean (fun y =>
        f (crop (z := v) (W := S) Subset.rfl y) * g (relative q U s x (StatisticalMechanics.move v S) y)) := by
  rw [← (table_crop hq hh (z := v) (W := S) (V := StatisticalMechanics.move v S) Subset.rfl).mean]
  simp only [translated,Function.comp_apply,relocate_crop]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
