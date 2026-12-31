module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Insert

/-! Verify a sparse reading by varying the occupied slots one at
a time. Point tests may determine a proper subspace of the dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset Function
open scoped Classical

variable {E I J W : Type} {T : (E → ℝ) → Prop}

def Tested [DecidableEq I] (T : (E → ℝ) → Prop) (L : (I → E) → ℝ) :=
  ∀ X i, T (fun x => L (update X i x))

def Identifies (T : (E → ℝ) → Prop) (point : W → E) :=
  ∀ f g, T f → T g → (∀ w, f (point w) = g (point w)) → f = g

theorem aligned [DecidableEq I] [DecidableEq J] {f : J → I}
    (hf : Function.Injective f) (X : I → E) (j : J) (x : E) :
    update X (f j) x ∘ f = update (X ∘ f) j x := by
  funext k
  by_cases he : k = j
  · subst k; simp
  rw [Function.comp_apply,update_of_ne (hf.ne he),update_of_ne he]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    [DecidableEq I] [DecidableEq J] {point : W → E}
    {P : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ}
    {e : E} {L : (J → E) → ℝ} {f : J → I}

theorem verify (ht : Identifies T point) (hp : Tested T P) (hl : Tested T L)
    (hf : Function.Injective f)
    (h : ∀ X : I → E, (∀ i, i ∉ Set.range f → X i = e) →
      (∀ j, ∃ w, X (f j) = point w) → P X = L (X ∘ f)) :
    Insert P e f L := by
  have aux (s : Finset J) (X : I → E)
      (he : ∀ i, i ∉ Set.range f → X i = e)
      (hx : ∀ j, j ∉ s → ∃ w, X (f j) = point w) : P X = L (X ∘ f) := by
    induction s using Finset.induction_on generalizing X with
    | empty => exact h X he fun j => hx j (notMem_empty _)
    | @insert j s hj ih =>
      have hu (w : W) : P (update X (f j) (point w)) =
          L (update (X ∘ f) j (point w)) := by
        rw [← aligned hf]
        refine ih _ (fun i hi => ?_) (fun k hk => ?_)
        · rw [update_of_ne (show i ≠ f j from fun h => hi ⟨j,h.symm⟩)]
          exact he _ hi
        by_cases hh : k = j
        · subst k; exact ⟨w,update_self ..⟩
        rw [update_of_ne (hf.ne hh)]
        exact hx k (by simpa only [mem_insert,hh,false_or] using hk)
      have hh := congrFun (ht _ _ (hp X (f j)) (hl (X ∘ f) j) hu) (X (f j))
      change P (update X (f j) (X (f j))) = L (update (X ∘ f) j ((X ∘ f) j)) at hh
      rwa [update_eq_self,update_eq_self] at hh
  exact fun X he => aux univ X he fun j hj => (hj (mem_univ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
