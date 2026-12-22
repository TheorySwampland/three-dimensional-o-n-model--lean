module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Route
public import Mathlib.Data.Set.Finite.List

/-! On each fixed list of numbered bonds the entire open-trail law is
a finite weighted sum. The atoms record ordered vertices, so a test
may inspect visits at several sites on the same trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY
open scoped Classical

variable {I : Type} [Fintype I]

/-- All vertex sequences obtainable by consuming distinct bond copies. -/
def routes (l : List (I × I)) (a b : I) : Finset (List I) :=
  (List.finite_length_le I (l.length + 1)).toFinset.filter fun t => ∃ s, Route l a b t s

theorem mem_routes {l : List (I × I)} {a b : I} {t : List I} :
    t ∈ routes l a b ↔ ∃ s, Route l a b t s := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨s,hs⟩ := h
  rw [Set.Finite.mem_toFinset]
  exact (Nat.le_add_right _ _).trans_eq hs.length_eq

variable [DecidableEq I] (l : List (I × I)) (a b : I)

/-- Mass on an ordered vertex sequence, summed over eligible bond copies. -/
def atom (t : List I) : ℝ := trail l a b fun w => if w = t then 1 else 0

theorem atom_nonneg (t : List I) : 0 ≤ atom l a b t :=
  trail_nonneg l a b fun _ => by split <;> simp

theorem atom_eq_zero_of_not_mem {t : List I} (ht : t ∉ routes l a b) : atom l a b t = 0 := by
  unfold atom
  refine Eq.trans ?_ (trail_zero l a b)
  apply trail_congr
  intro u s hu
  exact ite_eq_right (fun he : u = t => ht (he ▸ mem_routes.mpr ⟨s,hu⟩))

theorem trail_eq_sum (f : List I → ℝ) :
    trail l a b f = ∑ t ∈ routes l a b, atom l a b t * f t := by
  let F := fun (u t : List I) => f u * if t = u then 1 else 0
  calc
    _ = trail l a b (fun t => ∑ u ∈ routes l a b, F u t) := by
      apply trail_congr
      intro t s ht
      have hm : t ∈ routes l a b := mem_routes.mpr ⟨s,ht⟩
      simp [F,hm]
    _ = _ := by
      rw [trail_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm,atom]
      exact trail_const_mul l a b _ _

theorem sum_atom :
    ∑ t ∈ routes l a b, atom l a b t = orient l (evaluation a / evaluation b) := by
  rw [← trail_total,trail_eq_sum]
  simp

theorem sum_atom_hit (x : I) :
    ∑ t ∈ routes l a b, atom l a b t * hit x t =
      orient l (evaluation a * evaluation b / evaluation x ^ 2) := by
  rw [← trail_eq_sum,trail_hit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
