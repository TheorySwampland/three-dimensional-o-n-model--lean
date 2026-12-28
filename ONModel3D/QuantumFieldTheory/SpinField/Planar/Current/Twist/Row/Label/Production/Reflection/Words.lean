module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pattern
import Mathlib.Tactic.Tauto

/-! The doubled estimate bounds every surviving word after
the two marked weak paths have been chosen. All original and
auxiliary sites stay inside the finite tile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection

open MeasureTheory NonGaussian
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Threshold (axial)
open NonGaussian.NearLeg.Label (far_ne)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Moment (leftWord labels_join two_sites shuffle)

variable {ν : Scaling.Collision.State} {G : NonGaussian.Relative.Weak.State} {D : Finset Site}
    {B g C : ℝ} {m r s : ℕ} {X Y P N : List Site} {a d : Site}

theorem Doubled.pair (h : Doubled ν G D m r s B g C) (hν : Active ν) (hr : 0 < r)
    (hs : 72*r ≤ s) (hg : axial ν r ≤ g)
    (ho : (X++Y++(P++N)).Pairwise (Far s))
    (hm : X.length + Y.length ≤ m) (ht : P.length + N.length = 2)
    (hb : 2*X.length+P.length = 2*Y.length+N.length)
    (hz : ∀ z ∈ X++Y++P++N, z ∈ D) :
    G.read (leftWord X Y P N) ≤ C * B^(X.length+Y.length) * g := by
  obtain ⟨a,d,he⟩ := two_sites (Z := P++N) (by rwa [List.length_append])
  rw [he] at ho
  obtain ⟨ho,hu,hv⟩ := List.pairwise_append.mp ho
  have had := (List.pairwise_cons.mp hu).1 _ List.mem_cons_self
  have hp : Moment.Pattern X Y [] a d r s := by
    refine ⟨by simpa,?_,?_,far_ne (by omega : 0 < s) had⟩
    · intro x hx
      rw [List.append_nil] at hx
      exact (hv _ hx _ List.mem_cons_self).symm.mono hs
    intro x hx
    rw [List.append_nil] at hx
    exact (hv _ hx _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm.mono hs
  have hh : twoPoint ν (d-a) ≤ g := by
    refine le_trans ?_ hg
    apply hν.magnetic_order.le_axis
    rw [← dist_eq_norm]
    exact had.symm.mono (by omega)
  have hi := h hp (show (P++N).Perm [a,d] from by rw [he])
    hm (by simp) hb le_rfl hh hz
  simpa only [List.length_nil,pow_zero,mul_one,mul_assoc] using hi

theorem Doubled.extra (h : Doubled ν G D m r s B g C) (hν : Active ν) (hr : 0 < r)
    (hs : 72*r ≤ s) (hg : axial ν r ≤ g)
    (ho : (X++Y++(P++N)).Pairwise (Far s))
    (hl : ∀ x ∈ X++Y++(P++N), Far (72*r) a x)
    (hd : ∀ x ∈ X++Y++(P++N), Far (72*r) d x)
    (hm : X.length + Y.length ≤ m) (ht : P.length + N.length = 2)
    (hb : 2*X.length+P.length = 2*Y.length+N.length)
    (hz : ∀ z ∈ X++Y++(P++[a])++(N++[d]), z ∈ D) :
    G.read (leftWord X Y (P++[a]) (N++[d])) ≤
      C * B^(X.length+Y.length) * g * (g + twoPoint ν (d-a)) := by
  have h0 := (hν.axial_nonneg _).trans hg
  by_cases he : a = d
  · subst a
    have hu : twoPoint ν (d-d) = 1 := by
      rw [← hν.corr_dipole,div_self',Dipole.corr_one]
    have he' : leftWord X Y (P++[d]) (N++[d]) = leftWord X Y P N := by
      rw [leftWord,leftWord,labels_join,labels_join,← mul_assoc,mul_div_mul_right_eq_div]
    rw [he',hu]
    have hi := h.pair hν hr hs hg ho hm ht hb (fun z h => hz z (by
      simp only [List.mem_append] at h ⊢
      tauto))
    exact hi.trans (le_mul_of_one_le_right ((G.nonneg _).trans hi)
      (le_add_of_nonneg_left h0))
  have hp : Moment.Pattern X Y (P++N) a d r s := ⟨ho,hl,hd,he⟩
  have hperm : ((P++[a])++(N++[d])).Perm (a::d::(P++N)) :=
    ((List.perm_append_singleton _ _).append (List.perm_append_singleton _ _)).trans
      (List.perm_middle.cons _)
  have hl' : (P++N).length = 2 := by rwa [List.length_append]
  have hn := hν.twoPoint_nonneg (d-a)
  have hi := h hp hperm hm hl'.le (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (le_add_of_nonneg_right hn) (le_add_of_nonneg_left h0) hz
  rw [hl',Return.Label.rate_sq hν] at hi
  have h' : 0 ≤ C * B^(X.length+Y.length) := by
    have hz : 0 < (g+twoPoint ν (d-a)) * axial ν r :=
      mul_pos (add_pos_of_pos_of_nonneg ((hν.axial_pos r).trans_le hg) hn) (hν.axial_pos r)
    rw [← mul_assoc] at hi
    exact nonneg_of_mul_nonneg_left ((G.nonneg _).trans hi) hz
  refine hi.trans ?_
  rw [← mul_assoc C]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (add_nonneg h0 hn)) h').trans_eq (by ring)

theorem Doubled.words (h : Doubled ν G D m r s B g C) (hν : Active ν) (hr : 0 < r)
    (hs : 72*r ≤ s) (hg : axial ν r ≤ g) : Reflected ν G D m s B g C := by
  intro X Y U A E J F W M V N H ho he hm hb hx hu hw hc hz
  have hmem : ∀ z ∈ E++Y++(A++V)++(J++N), z ∈ D := by
    intro z h
    apply hz
    simp only [List.mem_append] at h ⊢
    rw [hx.mem_iff,hu.mem_iff,hw.mem_iff]
    simp only [List.mem_append]
    tauto
  have hh := shuffle (Y := Y) hx hu
  have ho' := hh.spread ho
  have hl := hx.length_eq
  rw [List.length_append] at hl
  have hm' : E.length+Y.length ≤ m := by omega
  rcases he with ⟨rfl,rfl,rfl⟩|⟨a,d,rfl,rfl,he,rfl⟩
  · have hv : M++V = [] := List.perm_nil.mp hw.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hv
    rw [List.length_nil] at hc
    simp only [List.append_nil,List.length_nil,Nat.add_zero,pow_one,ite_self,mul_one]
    simp only [List.append_nil] at hmem
    exact h.pair hν hr hs hg ho' hm' (by omega) (by omega) hmem
  rcases List.append_eq_singleton_iff.mp hw.symm.eq_singleton with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [List.length_nil] at hc
    have hi := h.extra hν hr hs hg ho' (a := a) (d := d)
      (fun x hz => (he _ (hh.mem hz)).1.mono hs)
      (fun x hz => (he _ (hh.mem hz)).2.mono hs) hm' (by omega) (by omega) hmem
    have hg' := (hν.axial_pos _).trans_le hg
    refine hi.trans_eq ?_
    simp only [List.length_cons,List.length_nil,Nat.zero_add,ite_true]
    field_simp
    ring
  have hj : (E++Y++(A++(J++[d]))).Pairwise (Far s) := by
    rw [← List.append_assoc A J,← List.append_assoc]
    refine List.pairwise_append.mpr ⟨ho',by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (he _ (hh.mem hx)).2.symm
  simp only [List.length_cons,List.length_nil] at hc
  simp only [List.append_nil,List.length_nil,Nat.add_zero,pow_one,List.cons_ne_nil,
    ite_false,mul_one]
  simp only [List.append_nil] at hmem
  exact h.pair hν hr hs hg hj hm' (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,List.length_cons,List.length_nil];omega) hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection
