module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Draw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-! Reveal disjoint parts of the marked edge set in either order.
The first part may be all internal bonds of a smaller box or just
one edge. Events need only agree on subsets of the sampled set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

variable {e : Bond} {B C A : Finset Bond}

theorem weight_insert_open (he : e ∉ B) (β : ℝ) (t : Site → ℝ) (A : Finset Bond) :
    weight β (insert e B) t (insert e A) = prob β t e * weight β B t A := by
  rw [weight,Finset.prod_insert he,ite_eq_left (Finset.mem_insert_self ..),weight]
  refine congrArg (prob β t e * ·) (Finset.prod_congr rfl fun d hd => ?_)
  have hne : d ≠ e := fun h => he (h ▸ hd)
  simp [hne]

theorem weight_insert_closed (he : e ∉ B) (hA : e ∉ A) (β : ℝ) (t : Site → ℝ) :
    weight β (insert e B) t A = (1 - prob β t e) * weight β B t A := by
  rw [weight,Finset.prod_insert he,ite_eq_right hA,weight]

theorem draw_empty (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β ∅ t F = F ∅ := by simp [draw,weight]

theorem draw_insert (he : e ∉ B) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β (insert e B) t F =
      (1 - prob β t e) * draw β B t F +
        prob β t e * draw β B t (fun A => F (insert e A)) := by
  rw [draw,Finset.sum_powerset_insert he,draw,draw,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun A hA => ?_)
    (Finset.sum_congr rfl fun A _ => ?_)
  · rw [weight_insert_closed he (fun h => he (Finset.mem_powerset.mp hA h)),mul_assoc]
  rw [weight_insert_open he,mul_assoc]

theorem draw_erase (he : e ∈ B) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β B t F = (1 - prob β t e) * draw β (B.erase e) t F +
      prob β t e * draw β (B.erase e) t (fun A => F (insert e A)) := by
  simpa only [Finset.insert_erase he] using draw_insert (Finset.notMem_erase e B) β t F

theorem draw_singleton (β : ℝ) (t : Site → ℝ) (e : Bond) (F : Finset Bond → ℝ) :
    draw β {e} t F = (1 - prob β t e) * F ∅ + prob β t e * F {e} := by
  simpa [draw_empty] using draw_insert (Finset.notMem_empty e) β t F

theorem draw_union (hd : Disjoint B C) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β (B ∪ C) t F = draw β B t (fun A => draw β C t (fun D => F (A ∪ D))) := by
  induction B using Finset.induction_on generalizing F with
  | empty => simp [draw_empty]
  | @insert e B he ih =>
    obtain ⟨he',hd'⟩ := Finset.disjoint_insert_left.mp hd
    have hn : e ∉ B ∪ C := by simp [he,he']
    rw [Finset.insert_union,draw_insert hn,draw_insert he]
    simp only [ih hd',Finset.insert_union]

theorem draw_split (h : B ⊆ C) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β C t F = draw β B t (fun A => draw β (C \ B) t (fun D => F (A ∪ D))) := by
  simpa only [Finset.union_sdiff_of_subset h] using
    draw_union (Finset.disjoint_sdiff (s := B) (t := C)) β t F

theorem draw_outer (h : B ⊆ C) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β C t F = draw β (C \ B) t (fun D => draw β B t (fun A => F (A ∪ D))) := by
  have he := draw_union (Finset.sdiff_disjoint (s := B) (t := C)) β t F
  rw [Finset.union_comm,Finset.union_sdiff_of_subset h] at he
  simpa only [Finset.union_comm] using he

theorem draw_restrict (h : B ⊆ C) (β : ℝ) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    draw β C t (fun A => F (A ∩ B)) = draw β B t F := by
  rw [draw_split h]
  refine draw_congr fun A hA => ?_
  refine Eq.trans ?_ (draw_const β (C \ B) t (F A))
  refine draw_congr fun D hD => ?_
  have hd : Disjoint D B := Finset.sdiff_disjoint.mono_left hD
  rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hA,
    Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.union_empty]

theorem draw_open (he : e ∈ B) (β : ℝ) (t : Site → ℝ) :
    draw β B t (fun A => if e ∈ A then 1 else 0) = prob β t e := by
  have h : {e} ⊆ B := Finset.singleton_subset_iff.mpr he
  have h' := draw_restrict h β t (fun A => if e ∈ A then 1 else 0)
  simpa [draw_singleton] using h'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
