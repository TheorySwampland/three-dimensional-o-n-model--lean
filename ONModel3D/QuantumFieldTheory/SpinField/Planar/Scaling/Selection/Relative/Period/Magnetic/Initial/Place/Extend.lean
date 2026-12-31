module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Joint

/-! A substitution in one fixed coordinate of two separately tested
expressions is determined by their values with points in all remaining
coordinates. No norm-density statement about point masses is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Slot (Mass Local point)
open Function (update update_self update_of_ne update_eq_self)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ}
    {f g : (Fin n → Mass F u) → ℝ}

theorem mixed (η : Wide) (i : Fin n) (a b : Mass F u) (hf : Separate f) (hg : Separate g)
    (h : ∀ x : Fin n → Local F u,
      f (Function.update (fun j => point η (x j)) i a) =
        g (Function.update (fun j => point η (x j)) i b))
    (Y : Fin n → Mass F u) :
    f (Function.update Y i a) = g (Function.update Y i b) := by
  have hh (s : Finset (Fin n)) (y : Fin n → Mass F u)
      (hy : ∀ j ∉ s, ∃ w, y j = point η w) :
      f (Function.update y i a) = g (Function.update y i b) := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose x hx using fun j => hy j (notMem_empty _)
      rw [funext hx]
      exact h x
    | @insert j s hj ih =>
      have hp (w : Local F u) (k) (hk : k ∉ s) :
          ∃ v, Function.update y j (point η w) k = point η v := by
        by_cases he : k = j
        · subst k
          exact ⟨w,update_self ..⟩
        rw [update_of_ne he]
        exact hy k (by simpa only [mem_insert,he,false_or] using hk)
      by_cases he : i = j
      · subst j
        let w : Local F u := ⟨Placement.empty,Placement.valid_empty F u⟩
        simpa only [Function.update_idem] using ih _ (hp w)
      have heq := (hf (Function.update y i a) j).ext_point η (hg (Function.update y i b) j)
      have swap (v c : Mass F u) :
          Function.update (Function.update y i c) j v =
            Function.update (Function.update y j v) i c := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [he]
        by_cases hl : k = j
        · subst k
          simp [Ne.symm he]
        simp [hk,hl]
      have ha (w) : f (Function.update (Function.update y i a) j (point η w)) =
          g (Function.update (Function.update y i b) j (point η w)) := by
        rw [swap,swap]
        exact ih _ (hp w)
      have ht := congrFun (heq ha) (y j)
      rw [swap,swap,update_eq_self] at ht
      exact ht
  exact hh univ Y (fun j hj => (hj (mem_univ j)).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
