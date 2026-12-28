module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Pressure
import Mathlib.Tactic.Ring

/-! Rooting at one object turns the weighted sum into the absolute
mass of the corresponding insertion. Restricting a family cancels
every coefficient supported away from the deleted objects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Finset Gas
open scoped Classical

variable {I : Type*} {r : I → ℝ} {s : Finset I} {i : I}

def roots (s : Finset I) (i : I) := s.powerset.filter fun t => i ∈ t

def root (r : I → ℝ) (s : Finset I) (f : Finset I → ℂ) (i : I) :=
  ∑ t ∈ roots s i, weight r t * ‖difference f t‖

theorem mem_roots {t : Finset I} : t ∈ roots s i ↔ t ⊆ s ∧ i ∈ t := by
  rw [roots,mem_filter,mem_powerset]

theorem root_insert (r : I → ℝ) (f : Finset I → ℂ) (hi : i ∉ s) :
    root r (insert i s) f i = r i * mass r s (fun t => f (insert i t) - f t) := by
  rw [root,roots,sum_filter,sum_powerset_insert hi,mass,mul_sum]
  rw [sum_eq_zero (s := s.powerset) (f := fun t =>
    if i ∈ t then weight r t * ‖difference f t‖ else 0)
    (fun _ ht => ite_eq_right (notMem_mono (mem_powerset.mp ht) hi)),zero_add]
  refine sum_congr rfl fun t ht => ?_
  have hu := notMem_mono (mem_powerset.mp ht) hi
  rw [ite_eq_left (mem_insert_self _ _),difference.step f hu,weight,prod_insert hu,weight,mul_assoc]

variable (G : Gas I) (s b : Finset I) (f : Finset I → ℂ)

theorem delete (r : I → ℝ) :
    mass r s (fun t => f (G.avoid t b) - f t) =
      ∑ t ∈ G.removedSets s b, weight r t * ‖difference f t‖ := by
  have he : G.removedSets s b = s.powerset.filter fun t => ¬t ⊆ G.avoid s b := by
    ext t
    simp [removedSets]
  rw [mass,he,sum_filter]
  refine sum_congr rfl fun t ht => ?_
  have hh : difference (fun v => f (G.avoid v b) - f v) t =
      difference (fun v => f (G.avoid v b)) t - difference f t := by
    simp only [difference,mul_sub,sum_sub_distrib]
  rw [hh]
  by_cases ha : t ⊆ G.avoid s b
  · have hu : difference (fun v => f (G.avoid v b)) t = difference f t := by
      refine coefficient_eq fun v hv => congrArg f (Subset.antisymm (G.avoid_subset v b) ?_)
      exact G.avoid_iff.mpr ⟨Subset.rfl,(G.avoid_iff.mp (hv.trans ha)).2⟩
    rw [hu,sub_self,norm_zero,mul_zero,ite_eq_right (not_not.mpr ha)]
  have hx := G.affects.mp (show t ∈ G.removedSets s b from
    mem_sdiff.mpr ⟨ht,fun hm => ha (mem_powerset.mp hm)⟩)
  obtain ⟨_,x,htx,y,hy,hxy⟩ := hx
  have hu : difference (fun v => f (G.avoid v b)) t = 0 := by
    refine difference.irrelevant _ htx fun v _ => congrArg f ?_
    have hn : ¬(∀ j ∈ b, ¬G.clash x j) := fun h => h y hy hxy
    simp only [avoid,filter_insert,ite_eq_right hn]
  rw [hu,zero_sub,norm_neg,ite_eq_left ha]

theorem delete_bound (hr : ∀ i, 1 ≤ r i) (i : I) :
    mass r s (fun t => f (G.avoid t {i}) - f t) ≤
      ∑ j ∈ G.contact s i, root r s f j := by
  rw [delete]
  refine charge (w := fun t => weight r t * ‖difference f t‖)
    (fun t => mul_nonneg (nonnegative hr t) (norm_nonneg _)) (G.contact s i) (roots s) ?_
  intro t ht
  obtain ⟨hs,j,hj,k,hk,hc⟩ := G.affects.mp ht
  rw [mem_singleton] at hk
  subst k
  exact ⟨j,mem_filter.mpr ⟨hs hj,G.symm hc⟩,mem_roots.mpr ⟨hs,hj⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
