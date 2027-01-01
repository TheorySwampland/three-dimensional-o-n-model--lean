module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Extend

/-! Normality in individual slots of a nested product extends identities on graph points to all local masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Initial (Separate Tested product_tested)
open Flow.Slot (point)
open Function (update update_self update_of_ne update_eq_self)
open Finset

theorem separate_eq (η : Wide) {f g : (Fin k → Mass F q) → ℝ}
    (hf : Separate f) (hg : Separate g)
    (h : ∀ x : Fin k → Flow.Slot.Local F q, f (point η ∘ x) = g (point η ∘ x))
    (Y : Fin k → Mass F q) : f Y = g Y := by
  have hh (s : Finset (Fin k)) (y : Fin k → Mass F q)
      (hy : ∀ j ∉ s, ∃ w, y j = point η w) : f y = g y := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose x hx using fun j => hy j (notMem_empty _)
      rw [funext hx]
      exact h x
    | @insert j s hj ih =>
      have he := (hf y j).ext_point η (hg y j)
      have hm (w : Flow.Slot.Local F q) :
          f (Function.update y j (point η w)) = g (Function.update y j (point η w)) := by
        refine ih _ fun i hi => ?_
        by_cases h' : i = j
        · subst i
          exact ⟨w,update_self ..⟩
        rw [update_of_ne h']
        exact hy i (by simp [h',hi])
      simpa only [update_eq_self] using congrFun (he hm) (y j)
  exact hh univ Y (fun i hi => (hi (mem_univ i)).elim)

def Normal (f : (Fin k → Mass F q) → Mass F u) : Prop :=
  ∀ t, Separate (fun x => N.eval _ (f x) t)

theorem product_normal (L : Layout F q u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) :
    Normal (L.product η hA hq) :=
  fun t y i => product_tested L η hA hq y i t

theorem Normal.ext (η : Wide) {f g : (Fin k → Mass F q) → Mass F u}
    (hf : Normal f) (hg : Normal g)
    (h : ∀ x : Fin k → Flow.Slot.Local F q, f (point η ∘ x) = g (point η ∘ x))
    (Y : Fin k → Mass F q) : f Y = g Y :=
  N.ext fun t => separate_eq η (hf t) (hg t) (fun x => congrArg (fun z => N.eval _ z t) (h x)) Y

variable {m : Fin k → ℕ} {r : ℕ}

theorem Normal.chain (e : (Σ i, Fin (m i)) ≃ Fin r)
    {f : (Fin k → Mass F u) → Mass F v}
    {g : ∀ i, (Fin (m i) → Mass F q) → Mass F u}
    (hf : Normal f) (hg : ∀ i, Normal (g i)) :
    Normal (fun x => f (fun i => g i (fun j => x (e ⟨i,j⟩)))) := by
  intro t y l
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
  let z (a) (b : Fin (m a)) := y (e ⟨a,b⟩)
  let w (a) := g a (z a)
  have he (M : Mass F q) :
      (fun a => g a (fun b => Function.update y (e ⟨i,j⟩) M (e ⟨a,b⟩))) =
        Function.update w i (g i (Function.update (z i) j M)) := by
    funext a
    by_cases ha : a = i
    · subst a
      rw [update_self]
      refine congrArg (g i) (funext fun b => ?_)
      by_cases hb : b = j
      · subst b
        rw [update_self,update_self]
      have hn : e ⟨i,b⟩ ≠ e ⟨i,j⟩ := fun h => hb (by simpa using e.injective h)
      rw [update_of_ne hn,update_of_ne hb]
    rw [update_of_ne ha]
    refine congrArg (g a) (funext fun b => ?_)
    exact update_of_ne (fun h => ha (congrArg Sigma.fst (e.injective h))) _ _
  obtain ⟨T,hT⟩ := hf t w i
  obtain ⟨P,hP⟩ := hg i T (z i) j
  refine ⟨P,fun M => ?_⟩
  dsimp only
  rw [he]
  exact (hT _).trans (hP M)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
