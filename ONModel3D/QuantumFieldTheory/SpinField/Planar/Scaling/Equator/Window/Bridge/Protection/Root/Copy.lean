module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Definition

/-! Distinguish one copy of a bond in a prescribed real color.
Removing it lowers the order of the configuration by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open StatisticalMechanics.PhaseDiagram.XY.Current (Arrow)
open scoped ENNReal Classical

variable {I E : Type} (g : Graph I E) (c : Fin 2) (e : E) (n : Config E)

def bump (c : Fin 2) (e : E) (n : Config E) : Config E :=
  n + Pi.single c (Pi.single e 1)

theorem bump_same : bump c e n c e = n c e + 1 := by
  simp [bump]

theorem bump_outer {j : Fin 2} (h : j ≠ c) : bump c e n j = n j := by
  simp [bump,h]

theorem bump_inner {f : E} (h : f ≠ e) : bump c e n c f = n c f := by
  simp [bump,h]

theorem bump_opp : bump c e n c.rev = n c.rev := by
  apply bump_outer
  exact (show ∀ c : Fin 2, c.rev ≠ c by decide) c

theorem bump_injective : Function.Injective (bump (E := E) c e) :=
  fun _ _ h => add_right_cancel h

theorem bump_exists (h : 0 < n c e) : ∃ m, n = bump c e m := by
  let r : Config E := Pi.single c (Pi.single e 1)
  have he : r ≤ n := by
    intro j f
    by_cases hj : j = c
    · subst j
      by_cases hf : f = e
      · subst f; simpa [r] using (show 1 ≤ n c e from h)
      simp [r,hf]
    simp [r,hj]
  exact ⟨n-r,funext fun i => funext fun j => (Nat.sub_add_cancel (he i j)).symm⟩

variable [Fintype E]

def count (n : Config E) := ∑ c, ∑ e, n c e

theorem count_bump : count (bump c e n) = count n + 1 := by
  simp only [count,bump,Pi.add_apply,Finset.sum_add_distrib]
  simp [Pi.single_apply,ite_apply]

variable [DecidableEq I]

theorem degree_bump (a : I) :
    d g (bump c e n c) a = d g (n c) a +
      ((if g.left e = a then 1 else 0) + (if g.right e = a then 1 else 0)) := by
  rw [d,d,← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase Finset.univ (fun f => (if g.left f = a then n c f else 0) +
      if g.right f = a then n c f else 0) (Finset.mem_univ e)]
  have hu : (∑ f ∈ Finset.univ.erase e, ((if g.left f = a then bump c e n c f else 0) +
        if g.right f = a then bump c e n c f else 0)) =
      ∑ f ∈ Finset.univ.erase e, ((if g.left f = a then n c f else 0) +
        if g.right f = a then n c f else 0) :=
    Finset.sum_congr rfl fun f hf => by rw [bump_inner c e n (Finset.mem_erase.mp hf).1]
  rw [hu,bump_same]
  split_ifs <;> omega

theorem degree_arrow (a : I) (u : Arrow E) :
    d g (bump c u.1 n c) a = d g (n c) a +
      ((if g.tail u = a then 1 else 0) + (if g.head u = a then 1 else 0)) := by
  rw [degree_bump]
  rcases u with ⟨e,_|_⟩ <;> simp [Graph.tail,Graph.head,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
end
