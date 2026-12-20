module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import NonzeroQFT.HankelPacket
public import Mathlib.Analysis.Analytic.Uniqueness

/-! An analytic gap concerns a relative translation of a single group.
The neighborhood condition is stated directly on product tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

namespace Wick

open Critical (RealTest)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

variable {n : ℕ}

def moveTests (w : Normal) (s : Finset (Fin n)) (t : ℝ) (f : Fin n → RealTest) :
    Fin n → RealTest := fun i => if i ∈ s then shiftProbe (t • w.vector) (f i) else f i

def SplitAt (w : Normal) (s : Finset (Fin n)) (a : ℝ) (f : Fin n → RealTest) : Prop :=
  (∀ i ∉ s, ∀ x, f i x ≠ 0 → w.level x < a) ∧
    (∀ i ∈ s, ∀ x, f i x ≠ 0 → a < w.level x)

def GapAnalytic (F : (Fin n → RealTest) → ℝ) : Prop :=
  ∀ (w : Normal) (s : Finset (Fin n)) (a : ℝ) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport (⇑(f i))) → SplitAt w s a f →
      AnalyticOnNhd ℝ (fun t => F (moveTests w s t f)) (Set.Ioi 0)

def LocalZero (F : (Fin n → RealTest) → ℝ) (x : Config 2 n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (⇑(f i))) →
    (∀ i y, f i y ≠ 0 → dist y (x i) < δ) → F f = 0

theorem moveTests_zero (w : Normal) (s : Finset (Fin n)) (f : Fin n → RealTest) :
    moveTests w s 0 f = f := by
  funext i
  ext x
  by_cases hi : i ∈ s <;> simp [moveTests,hi]

theorem moveTests_add (w : Normal) (s : Finset (Fin n)) (t u : ℝ) (f : Fin n → RealTest) :
    moveTests w s t (moveTests w s u f) = moveTests w s (t+u) f := by
  funext i
  ext x
  by_cases hi : i ∈ s <;> simp [moveTests,hi,add_smul,sub_sub]

theorem moveTests_compact (w : Normal) (s : Finset (Fin n)) (t : ℝ) {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (i : Fin n) :
    HasCompactSupport (⇑(moveTests w s t f i)) := by
  by_cases hi : i ∈ s
  · simp only [moveTests,hi,ite_true]
    exact (hf i).comp_homeomorph (Homeomorph.subRight (t • w.vector))
  · simpa only [moveTests,hi,ite_false] using hf i

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
