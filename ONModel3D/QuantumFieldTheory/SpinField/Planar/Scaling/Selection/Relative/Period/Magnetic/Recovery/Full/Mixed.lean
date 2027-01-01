module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Test

/-! Remove the remaining formal inputs from a one-site replacement.
After this extension, only the single varying input requires a
jet-valued test. All other slots can be fixed point diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Finset Function
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {X Ω Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k n : ℕ} {S : Submodule ℝ (X →L[ℝ] ℝ)} {p : Ω → X}

def Rows (S : Submodule ℝ (X →L[ℝ] ℝ)) (f : (Fin k → X) → Jet ℂ n) : Prop :=
  ∀ y i, Normal S (fun x => f (Function.update y i x))

def slot (i : Fin k) (f : (Fin k → X) → Jet ℂ n) (v : Values n X) (y : Fin k → X) :=
  ∑ j, f (Function.update y i (v j)) * basis n j

variable {f g : (Fin k → X) → Jet ℂ n}

theorem Rows.normal {i j : Fin k} (hf : Rows S f) (h : i ≠ j) (v : Values n X) (y : Fin k → X) :
    Normal S (fun x => slot i f v (Function.update y j x)) := by
  unfold slot
  refine Normal.sum (u := fun l x => f (Function.update (Function.update y j x) i (v l)) * basis n l)
    (fun l => Normal.mul ?_ _)
  have he (x : X) : Function.update (Function.update y j x) i (v l) = Function.update (Function.update y i (v l)) j x := by
    funext t
    by_cases ht : t = i
    · subst t; simp [h]
    by_cases hs : t = j
    · subst t; simp [h.symm]
    simp [ht,hs]
  simp_rw [he]
  exact hf _ _

theorem compare [Nonempty Ω] (i : Fin k) (hs : Separates S p)
    (hf : Rows S f) (hg : Rows S g) (v w : Values n X)
    (ht : ∀ z : Fin k → Ω, slot i f v (p ∘ z) = slot i g w (p ∘ z))
    (y : Fin k → X) :
    slot i f v y = slot i g w y := by
  have hh (s : Finset (Fin k)) (y : Fin k → X) (hy : ∀ j ∉ s, ∃ z, y j = p z) :
      slot i f v y = slot i g w y := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose z hz using fun j => hy j (notMem_empty _)
      rw [funext hz]
      exact ht z
    | @insert j s hj ih =>
      have hp (z : Ω) (l) (hl : l ∉ s) : ∃ b, Function.update y j (p z) l = p b := by
        by_cases he : l = j
        · subst l; exact ⟨z,update_self ..⟩
        rw [update_of_ne he]
        exact hy l (by simpa only [mem_insert,he,false_or] using hl)
      by_cases he : i = j
      · subst j
        simpa only [slot,Function.update_idem] using ih _ (hp (Classical.arbitrary Ω))
      have heq := (hf.normal he v y).ext (hg.normal he w y) hs (fun z => ih _ (hp z))
      simpa only [Function.update_eq_self] using congrFun heq (y j)
  exact hh univ y (fun j hj => (hj (mem_univ j)).elim)

theorem mixed [Nonempty Ω] (i : Fin k) (T : Values n (Y →L[ℝ] ℝ))
    (a b : (Fin k → X) → Y) (U V : Fin k → Values n X)
    (hs : Separates S p) (ha : Rows S (testAt T ∘ a)) (hb : Rows S (testAt T ∘ b))
    (h : ∀ l, l ≠ i → U l = V l)
    (ht : ∀ z : Fin k → Ω,
      slot i (testAt T ∘ a) (U i) (p ∘ z) = slot i (testAt T ∘ b) (V i) (p ∘ z)) :
    pair T (Local.multiply n a U) = pair T (Local.multiply n b V) :=
  single i T a b U V h (compare i hs ha hb (U i) (V i) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
