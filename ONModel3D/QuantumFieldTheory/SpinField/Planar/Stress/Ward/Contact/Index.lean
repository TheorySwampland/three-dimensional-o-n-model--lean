module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.OrbitIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Angular

/-! Reindex the split correlator at a separated mark. The active position
may occupy any slot of the magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {x : Point 2} {h ρ : ℝ}

def leadIndex (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans (finSuccEquiv' i).symm

def extendIndex (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv n).trans e.optionCongr).trans (finSuccEquiv n).symm

theorem leadIndex_apply {α : Type} (f : Fin (n+1) → α) (i : Fin (n+1)) :
    f ∘ leadIndex i = Fin.cons (f i) (f ∘ i.succAbove) := by
  funext j
  cases j using Fin.cases <;> simp [leadIndex]

theorem extendIndex_cons {α : Type} (a : α) (f : Fin n → α) (e : Equiv.Perm (Fin n)) :
    (Fin.cons a f : Fin (n+1) → α) ∘ extendIndex e = Fin.cons a (f ∘ e) := by
  funext j
  cases j using Fin.cases <;> simp [extendIndex]

theorem distinct_split {y : Config 2 n} (hy : Function.Injective y)
    (hh : 0 < h) (hd : ∀ j, h < radius (y j - x)) (k : Fin 3) (s : Bool) :
    Function.Injective (Fin.cons (x + h • faceDirection k s)
      (Fin.cons (x - h • faceDirection k s) y)) := by
  let v : Config 2 n := fun j => y j - x
  have hv : Function.Injective v := fun _ _ he => hy (sub_left_inj.mp he)
  have he := (show Function.Injective (fun p : Point 2 => p + x) from
    fun _ _ h => add_right_cancel h).comp (split_distinct hv hd hh k s)
  rw [Fin.comp_cons, Fin.comp_cons] at he
  have ht : (fun p : Point 2 => p + x) ∘ v = y := funext fun _ => sub_add_cancel _ _
  rw [ht, add_comm _ x, add_comm _ x, ← sub_eq_add_neg] at he
  exact he

theorem split_permute (hc : G.IsConformal (fun _ => Δ))
    {y : Config 2 n} (hy : Function.Injective y)
    (hh : 0 < h) (hd : ∀ j, h < radius (y j - x)) (l : Fin n → Fin 2)
    (A : Tensor) (e : Equiv.Perm (Fin n)) :
    splitStress G Δ B h A x (.inl ∘ (l ∘ e)) (y ∘ e) =
      splitStress G Δ B h A x (.inl ∘ l) y := by
  unfold splitStress
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_))
  have hp := hc.permutation (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l))) _
    (distinct_split hy hh hd k s) (extendIndex (extendIndex e))
  simp only [extendIndex_cons] at hp
  exact hp

theorem split_marked (hc : G.IsConformal (fun _ => Δ))
    {y : Config 2 (n+1)} (hy : Function.Injective y)
    (hh : 0 < h) (hd : ∀ j, h < radius (y j - x)) (l : Fin (n+1) → Fin 2)
    (A : Tensor) (i : Fin (n+1)) (he : y i = ρ • z + x) :
    splitStress G Δ B h A x (.inl ∘ l) y =
      marked G Δ B h ρ A x (l i) (l ∘ i.succAbove) (y ∘ i.succAbove) z := by
  rw [← split_permute hc hy hh hd l A (leadIndex i), leadIndex_apply, leadIndex_apply y,
    he, marked]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
