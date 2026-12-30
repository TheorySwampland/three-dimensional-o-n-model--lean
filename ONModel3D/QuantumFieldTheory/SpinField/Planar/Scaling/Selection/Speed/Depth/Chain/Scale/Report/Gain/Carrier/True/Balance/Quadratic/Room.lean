module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Block

/-! The omitted cells and the clipped shell are observable from
the exterior of a smaller block box. The comparison leaves a gap between
that box and all omitted cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset
open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine child group grid index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open scoped Classical

variable {P : Precision} {A : Type} {m s a N n r : ℕ} {v i : Site}
    {f : ∀ r, Word A r → ℝ}

structure Room (m s a n N : ℕ) : Prop where
  cover : a+s ≤ N
  separation : n+s ≤ a
  inner : 3*combine a m ≤ 2*combine N m
  cutoff : s ≤ combine N m / 16
  size : 4 ≤ combine N m

theorem room (m : ℕ) (hs : 16 ≤ s) (hN : 64*s ≤ N) : Room m s (16*s) (3*s) N := by
  have h₁ : s ≤ s*width m := Nat.le_mul_of_pos_right _ (width_pos _)
  have h₂ : s*width m ≤ N*width m := Nat.mul_le_mul_right _ (by omega)
  have h₃ : 64*(s*width m) ≤ N*width m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hN
  have h₄ : m ≤ s*width m := by
    exact le_trans (show m ≤ width m by unfold width; omega)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < s))
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [combine,combine,mul_assoc 16 s]
    omega
  · unfold combine
    omega
  · unfold combine
    omega

def Outside (n : ℕ) (F : Word A N → ℝ) : Prop :=
  ∀ x y, (∀ i : ↥(box N), i.val ∉ box n → x i = y i) → F x = F y

theorem placed_outside (g : Word A s → ℝ) (hv : v ∉ box (n+s)) :
    Outside n (placed g N v) := by
  intro x y he
  unfold placed
  split
  · rename_i h
    refine congrArg g (funext fun i => he (atSite h i) ?_)
    intro hi
    have hx : v+i.val ∈ box n := hi
    exact hv (by simpa only [add_neg_cancel_right] using add_inside hx (neg_inside i.property) le_rfl)
  rfl

theorem ungroup_agrees {x y : Word (Word A m) N}
    (he : ∀ i : ↥(box N), i.val ∉ box n → x i = y i)
    (j : ↥(box (combine N m))) (hj : j.val ∉ box (combine n m)) :
    (group A N m).symm x j = (group A N m).symm y j := by
  let i := ((grid N m).symm j).1
  have hi : i.val ∉ box n := fun h => hj (index_iff.mp h)
  exact congrFun (he i hi) ((grid N m).symm j).2

variable [Fintype A] [MeasurableSpace A]
open Reference

def rim (P : Precision) (p : Letters A) (f : ∀ r, Word A r → ℝ)
    (s a : ℕ) (x : Word (Word A m) N) :=
  let y := (group A N m).symm x
  energy (stub P f s) (combine N m) y -
    (∑ v ∈ box a, placed (chunk m (trimmed P f s)) N v x) +
    shell P p (combine a m) (combine N m) f y

theorem Room.rim (h : Room m s a n N) (P : Precision) (p : Letters A)
    (f : ∀ r, Word A r → ℝ) :
    Outside n (Balance.rim (N := N) (m := m) P p f s a) := by
  intro x y he
  have ha : box (combine a m) ⊆ box (3*combine N m/4) :=
    box_subset (by have := h.inner; omega)
  have hj : combine n m + s ≤ combine a m := by
    have h₁ := Nat.mul_le_mul_right (width m) h.separation
    rw [add_mul] at h₁
    have h₂ := Nat.le_mul_of_pos_right s (width_pos m)
    unfold combine
    omega
  have hb := ungroup_agrees he
  simp only [Balance.rim,chunk_sum P f h.cover,energy_cells P f h.cutoff,← sum_sdiff_eq_sub ha]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hu =>
    cell_agrees P f hj (mem_sdiff.mp hu).2 hb) ?_
  unfold shell
  refine congrArg (Spin.cut _) (congrArg _ (funext fun i => hb _ ?_))
  exact fun ht => (mem_sdiff.mp i.property).2 (box_subset (by omega : combine n m ≤ combine a m) ht)

theorem rim_bound (P : Precision) (p : Letters A) (f : ∀ r, Word A r → ℝ)
    (hN : Within P (combine N m)) (hs : Within P s) (ha : Within P a)
    (x : Word (Word A m) N) : |rim P p f s a x| ≤ P.H^7 := by
  have hm : Within P m := hN.lower (Nat.le_add_left _ _)
  apply P.abs_add (i := 6) (j := 5)
  · exact P.abs_sub (energy_bound hN f s _) (P.sum_bound (n := 4) _ ha.volume
      fun v _ => placed_bound (P.pow_pos _).le (chunk_bound hm hs f) N v x)
  exact Spin.cut_bound (P.pow_pos _).le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
