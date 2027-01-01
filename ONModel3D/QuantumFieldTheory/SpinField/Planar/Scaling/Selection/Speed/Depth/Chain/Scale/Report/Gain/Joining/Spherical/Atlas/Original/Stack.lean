module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial

/-! Flatten the collection of occupied cells. Recover the free
ordinary words after forgetting the temporary units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Column (windowRadius)
open Placement (stack)
open Mark (Interior)

variable {n : ℕ} {A B : ℝ}

def eraseUnits (w : Family) : Family :=
  ⟨w.1,fun j => .inl ((w.2 j).center,windowRadius,0)⟩

theorem erase_join (v w : Family) :
    eraseUnits (join v w) = join (eraseUnits v) (eraseUnits w) := by
  unfold eraseUnits join
  refine congrArg (Sigma.mk _) ?_
  funext j
  cases j using Fin.addCases <;> simp

theorem erase_stack (v : Fin n → Family) :
    eraseUnits (stack v) = stack (eraseUnits ∘ v) := by
  induction n with
  | zero =>
    unfold stack eraseUnits
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [stack,erase_join,ih,stack]
    rfl

theorem restore {v w : Family} (hc : eraseUnits v = eraseUnits w) (hw : Mark.Interior w)
    (hp : Plain v) : Mark.Interior v := by
  have hu : Mark.Interior (eraseUnits w) := ⟨fun _ => rfl,hw.2⟩
  rw [← hc] at hu
  exact ⟨hp,hu.2⟩

theorem legal_stack {w : Fin n → Family} (hw : ∀ i, Legal A B (w i).2)
    (h : Pairwise fun i j => FreePair A B (w i) (w j)) : Legal A B (stack w).2 := by
  induction n with
  | zero => exact fun {i} => Fin.elim0 i
  | succ n ih =>
    rw [stack]
    refine Legal.join (hw 0) (ih (w := fun i => w i.succ) (fun i => hw i.succ)
      (fun {_ _} hij => h ((Fin.succ_injective _).ne hij))) ?_
    exact (Placement.free_stack (w := fun i : Fin n => w i.succ) (fun i => h i.succ_ne_zero)).swap

theorem word_stack (v : Fin n → Family) :
    Mark.word ℝ (stack v) = ∏ i, Mark.word ℝ (v i) := by
  induction n with
  | zero =>
    rw [prod_of_isEmpty]
    exact prod_of_isEmpty (ι := Fin 0) _
  | succ n ih => rw [stack,Mark.word_join,Fin.prod_univ_succ,ih]

theorem cost_stack (c : ℝ) (v : Fin n → Family) : c^(stack v).1 = ∏ i, c^(v i).1 := by
  induction n with
  | zero => rw [prod_of_isEmpty]; exact pow_zero _
  | succ n ih =>
    rw [stack,Fin.prod_univ_succ]
    exact (pow_add c _ _).trans (congrArg (_ * ·) (ih _))

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
