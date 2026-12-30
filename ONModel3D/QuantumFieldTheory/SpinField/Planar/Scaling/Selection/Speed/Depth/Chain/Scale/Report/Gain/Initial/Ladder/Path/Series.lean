module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Finish

/-! The array of all observations at one depth in a fixed cube.
Both the number of observations and the word read by one observation
change with the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine combine_assoc grouped)
open UniqueCFT.Report (Law)
open Degrade (span span_eq update)
open scoped Classical

variable {F A B : Type} [Fintype A] {n N l : ℕ}

theorem enclose (n N i : ℕ) (hi : i ≤ N) :
    combine (tri (N-i)) (span n i) = span n N := by
  rw [span_eq,span_eq,← combine_assoc,← tri_add,Nat.sub_add_cancel hi]

theorem between (N i : ℕ) (hi : i < N) :
    tri (N-i) = combine (tri (N-(i+1))) 1 := by
  have h : N-i = N-(i+1) + 1 := by omega
  rw [h,tri_add]
  rfl

structure Series (F A : Type) [Fintype A] (n : ℕ) where
  read : ∀ i, Word F (span n i) → Law A
  step : ∀ i, ∃ J : Word A 1 → Law A, read (i+1) = update (read i) J

namespace Series

variable (U : Series F A n)

def tier (N i : ℕ) (hi : i ≤ N) :
    Word F (span n N) → Law (Word A (tri (N-i))) :=
  stack (enclose n N i hi) (U.read i)

theorem next [Nonempty A] (i : ℕ) (hi : i < N) :
    Next (U.tier N i hi.le) (U.tier N (i+1) hi) := by
  obtain ⟨J,hJ⟩ := U.step i
  unfold tier
  rw [hJ]
  exact advance (U.read i) J (between N i hi) (enclose n N i hi.le) (enclose n N (i+1) hi)

variable [Fintype F]

theorem read_tier (P : Sensor F 0 l) (N i : ℕ) (hi : i ≤ N) :
    row P (U.tier N i hi) = grouping (enclose n N i hi) (row P (U.read i)) :=
  row_stack P (U.read i) (enclose n N i hi)

theorem same_end (P : Sensor F 0 l) (N : ℕ) :
    Same (row P (U.tier N N le_rfl)) (row P (U.read N)) := by
  rw [read_tier]
  have h (g : ℕ) (hg : g = 0) (he : combine g (span n N) = span n N) :
      Same (grouping he (row P (U.read N))) (row P (U.read N)) := by
    subst g
    exact same_unit he _
  exact h _ (by simp [tri]) (enclose n N N le_rfl)

end Series

variable [Fintype F]

/-- An enclosing word drawn from an admissible fine reader. -/
def Origin (C : ∀ l, Sensor F 0 l → Prop) (n L : ℕ) (X : Sensor (Word F n) 0 L) :=
  ∃ (l : ℕ) (P : Sensor F 0 l), C l P ∧ ∃ h : combine n l = L, X = castWidth (grouped P n) h

theorem origin {C : ∀ l, Sensor F 0 l → Prop} {P : Sensor F 0 l} (h : C l P) (n : ℕ) :
    Origin C n (combine n l) (grouped P n) := ⟨l,P,h,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
