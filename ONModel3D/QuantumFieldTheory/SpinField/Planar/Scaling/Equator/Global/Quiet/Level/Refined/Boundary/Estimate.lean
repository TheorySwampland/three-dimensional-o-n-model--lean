module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local bound for the strip energy. The cost depends on the
number of strips meeting the small window. Even when the total
number of strips tends to infinity, all other terms vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Finset
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

variable {w : Window} {r : ℝ}

def count (d : ℕ) : ℝ := (4*d+5 : ℕ)

theorem count_pos (d : ℕ) : 0 < count d := by unfold count; positivity

theorem finite_sum {α : Type*} {W : Finset α} {g : α → ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ W, |g i| ≤ r) (hc : W.card ≤ 4*d+5) :
    |∑ i ∈ W, g i| ≤ count d * r := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hr

def spans (a : Strips ι) (k d : ℕ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, a.label i ≤ k+d ∧ k ≤ a.label i+d

omit [DecidableEq ι] in
theorem spans.mono (h : spans a k d S) (ht : T ⊆ S) : spans a k d T :=
  fun i hi => h i (ht hi)

theorem project_empty (a : Strips ι) (f : Finset ι → ℝ) : a.project f ∅ = f ∅ := by
  simp [Strips.project,Strips.two,Strips.level]

theorem band_empty (a : Strips ι) (e : Slot) : band a e ∅ = ∅ :=
  subset_empty.mp (band_subset ..)

theorem project_bound (hs : spans a k d S) (hr : 0 ≤ r) (he : f ∅ = 0)
    (h : ∀ e, |f (band a e S)| ≤ r) : |a.project f S| ≤ count d * r := by
  rw [projection]
  have hu : slots a ∩ near k d ⊆ slots a := inter_subset_left
  rw [← sum_subset hu (fun e h₁ h₂ => by
    have hm : band a e S = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
      have hi' := hs i (band_subset _ _ _ hi)
      exact h₂ (mem_inter.mpr ⟨h₁,near_of_band hi hi'.1 hi'.2⟩)
    rw [hm,he,mul_zero])]
  refine finite_sum hr (fun e _ => ?_) ((card_le_card inter_subset_right).trans (card_near _ _))
  rw [abs_mul,abs_coefficient,one_mul]
  exact h e

def paid (a : Strips ι) (S : Finset ι) (f : Finset ι → ℝ) (r : ℝ) : Prop :=
  ∀ l, |four f (a.level l S) (a.below l S) (a.level (l+1) S)| ≤ r

theorem paid.bound (h : paid a S f r) (hs : spans a k d S) (hr : 0 ≤ r) :
    |(f-a.project f) S| ≤ count d * r := by
  rw [Pi.sub_apply,abs_sub_comm,a.telescope]
  let V := Icc (k-(d+1)) (k+d)
  have hu : range a.last ∩ V ⊆ range a.last := inter_subset_left
  rw [← sum_subset hu (fun l h₁ h₂ => by
    have he : a.level (l+1) S = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
      obtain ⟨hi',hl⟩ := mem_filter.mp hi
      obtain ⟨h₃,h₄⟩ := hs i hi'
      exact h₂ (mem_inter.mpr ⟨h₁,mem_Icc.mpr (by omega)⟩)
    rw [he,four_swap,four_zero])]
  refine finite_sum hr (fun l _ => h l) ((card_le_card inter_subset_right).trans ?_)
  unfold V
  rw [Nat.card_Icc]
  omega

structure Paid (p : Grid ι) (S : Finset ι) (f : Finset ι → ℝ) (r : ℝ) : Prop where
  x : paid p.x S f r
  y : ∀ e, paid p.y (band p.x e S) f r
  z : ∀ e e', paid p.z (band p.y e' (band p.x e S)) f r

def factor (d : ℕ) : ℝ := count d + (count d)^2 + (count d)^3

theorem factor_pos (d : ℕ) : 0 < factor d := by
  have := count_pos d
  unfold factor
  positivity

theorem split (p : Grid ι) (f : Finset ι → ℝ) :
    p.energy f = (f-p.x.project f) + p.x.project (f-p.y.project f) +
      p.x.project (p.y.project (f-p.z.project f)) := by
  simp only [Grid.energy,Grid.project,Strips.project_sub]
  funext T
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem Paid.bound {c : ℕ × ℕ × ℕ} (h : Paid p S f r)
    (hs : ∀ i ∈ S, nearby p c d i) (hr : 0 ≤ r) : |p.energy f S| ≤ factor d * r := by
  have hx : spans p.x c.1 d S := fun i hi => (hs i hi).1
  have hy : spans p.y c.2.1 d S := fun i hi => (hs i hi).2.1
  have hz : spans p.z c.2.2 d S := fun i hi => (hs i hi).2.2
  have hc := count_pos d
  have h₁ := h.x.bound hx hr
  have h₂ : |p.x.project (f-p.y.project f) S| ≤ count d * (count d * r) :=
    project_bound hx (by positivity) (by rw [Pi.sub_apply,project_empty,sub_self])
      fun e => (h.y e).bound (hy.mono (band_subset ..)) hr
  have h₃ : |p.x.project (p.y.project (f-p.z.project f)) S| ≤ count d * (count d * (count d * r)) :=
    project_bound hx (by positivity) (by rw [project_empty,Pi.sub_apply,project_empty,sub_self])
      fun e => project_bound (hy.mono (band_subset ..)) (by positivity)
        (by rw [Pi.sub_apply,project_empty,sub_self])
        fun e' => (h.z e e').bound (hz.mono ((band_subset ..).trans (band_subset ..))) hr
  rw [split,Pi.add_apply,Pi.add_apply,factor]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
  refine (add_le_add (add_le_add h₁ h₂) le_rfl).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
