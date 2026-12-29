module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitData
import Mathlib.Tactic.Linarith

/-! # One cut with two endpoints

The rectangle has no upper edge. Extending a side past a fixed wall
removes that leg of the slit. The region between two offsets of this
rectangle pays for all active edges, including their corners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {q s d : ℝ} {x y : ℂ} {A C T : Set ℂ}

def Close (d : ℝ) (x y : ℂ) : Prop := |x.re-y.re| < d ∧ |x.im-y.im| < d

theorem close_of_norm (h : ‖x-y‖ < d) : Close d x y :=
  ⟨(Complex.abs_re_le_norm (x-y)).trans_lt h,(Complex.abs_im_le_norm (x-y)).trans_lt h⟩

theorem norm_bound (x y : ℂ) :
    ‖x-y‖ ≤ |x.re-y.re| + |x.im-y.im| :=
  Complex.norm_le_abs_re_add_abs_im (x-y)

def Small (s : ℝ) (x : ℂ) : Prop := |x.re| ≤ 9*s ∧ |x.im| ≤ 9*s

structure Reach where
  left : ℝ
  right : ℝ
  floor : ℝ

namespace Reach

variable (R : Reach)

def face (u : ℝ) (x : ℂ) : Prop :=
  R.left+u < x.re ∧ x.re < R.right-u ∧ R.floor+u < x.im

theorem transfer (h : R.face d x) (hc : Close d x y) : R.face 0 y := by
  obtain ⟨hl,hr,hb⟩ := h
  obtain ⟨⟨hl',hr'⟩,⟨_,hb'⟩⟩ := And.intro (abs_lt.mp hc.1) (abs_lt.mp hc.2)
  exact ⟨by linarith only [hl,hr'],by linarith only [hr,hl'],by linarith only [hb,hb']⟩

theorem loosen (h : R.face 0 x) (hd : 0 < d) : R.face (-d) x :=
  ⟨by linarith only [h.1,hd],by linarith only [h.2.1,hd],by linarith only [h.2.2,hd]⟩

theorem edges (h : R.face (-d) x) (hn : ¬ R.face d x) :
    |x.re-R.left| ≤ d ∨ |x.re-R.right| ≤ d ∨ |x.im-R.floor| ≤ d := by
  obtain ⟨hl,hr,hb⟩ := h
  by_cases h₁ : R.left+d < x.re
  · by_cases h₂ : x.re < R.right-d
    · have h₃ : ¬ R.floor+d < x.im := fun h₃ => hn ⟨h₁,h₂,h₃⟩
      exact .inr (.inr (abs_le.mpr ⟨by linarith only [hb],by linarith only [h₃]⟩))
    exact .inr (.inl (abs_le.mpr ⟨by linarith only [h₂],by linarith only [hr]⟩))
  exact .inl (abs_le.mpr ⟨by linarith only [hl],by linarith only [h₁]⟩)

theorem close_keep (h : R.face (3*d) y) (hc : Close d x y) (hd : 0 < d) : R.face d x := by
  obtain ⟨hl,hr,hb⟩ := h
  obtain ⟨⟨hl',hr'⟩,⟨hb',_⟩⟩ := And.intro (abs_lt.mp hc.1) (abs_lt.mp hc.2)
  exact ⟨by linarith only [hl,hl',hd],by linarith only [hr,hr',hd],by linarith only [hb,hb',hd]⟩

theorem close_wide (h : R.face (-d) x) (hc : Close d x y) (hd : 0 < d) : R.face (-(3*d)) y := by
  obtain ⟨hl,hr,hb⟩ := h
  obtain ⟨⟨hl',hr'⟩,⟨_,hb'⟩⟩ := And.intro (abs_lt.mp hc.1) (abs_lt.mp hc.2)
  exact ⟨by linarith only [hl,hr',hd],by linarith only [hr,hl',hd],by linarith only [hb,hb',hd]⟩

theorem build_below (b : ℝ) (hs : 0 < s) (hd : 0 < d) (hu : d ≤ s) (he : d = gap q s/1000)
    (L P : Port s A C T) (hp : 6*ρ*s ≤ ‖L.p-P.p‖)
    (ha : ∀ x ∈ A, R.face (3*d) x ∧ Small s x ∧ x.im ≤ b)
    (ht : ∀ x ∈ T, x.im ≤ b+s → ¬ R.face (-(3*d)) x)
    (hb : ∀ x ∈ C, R.face (-d) x → Small s x ∧ x.im ≤ b)
    (hac : Disjoint A C) (htc : Disjoint T C)
    (hf : ∀ x ∈ C, R.face (-d) x → ¬ R.face d x →
      ∀ y ∉ C, Close d x y → ‖x-L.p‖ < gap q s ∨ ‖x-P.p‖ < gap q s) :
    Nonempty (SlitData q s A C T) := by
  let W := {x ∈ C | R.face (-d) x ∧ ¬ R.face d x}
  let K := {x ∈ C | R.face d x}
  have hself (x : ℂ) : Close d x x := ⟨by simpa using hd,by simpa using hd⟩
  have ha' (x) (hx : x ∈ A) : R.face d x :=
    R.close_keep (ha x hx).1 (hself x) hd

  have hwide (x) (h : R.face d x) : R.face (-d) x :=
    R.loosen (R.transfer h (hself x)) hd
  have size (x) (hx : x ∈ A ∪ K ∪ W) : Small s x ∧ x.im ≤ b := by
    rcases hx with (hx|hx)|hx
    · exact (ha x hx).2
    · exact hb x hx.1 (hwide x hx.2)
    exact hb x hx.1 hx.2.1
  have ht' (x y) (hx : x ∈ A ∪ K ∪ W) (hy : y ∈ T) (h : R.face (-d) x)
      (hc : Close d x y) : False :=
    ht y hy (by linarith only [(size x hx).2,(abs_lt.mp hc.2).1,hu])
      (R.close_wide h hc hd)
  refine ⟨⟨W,K,0,L,P,hp,fun _ h => h.1,
    fun _ h => ⟨h.1,fun hh => hh.2.2 h.2⟩,
    disjoint_left.mpr (fun x hx hy => ht' x x (.inl (.inl hx)) hy (hwide x (ha' x hx)) (hself x)),hac,htc,?_,?_,?_,?_⟩⟩
  · intro x hx
    have h := (size x hx).1
    rw [sub_zero]
    exact (Complex.norm_le_abs_re_add_abs_im x).trans (by linarith only [hs,h.1,h.2])
  · intro x hx y hy
    rw [← he]
    apply le_of_not_gt
    intro hn
    have h₁ : R.face d x := hx.elim (ha' x) (fun h => h.2)
    have h₂ := R.loosen (R.transfer h₁ (close_of_norm hn)) hd
    rcases hy with h|h
    · exact ht' x y (.inl hx) h (hwide x h₁) (close_of_norm hn)
    exact h.1.2 ⟨h.1.1,h₂,fun hh => h.2 ⟨h.1.1,hh⟩⟩
  · intro x hx y hy
    rw [← he]
    apply le_of_not_gt
    intro hn
    exact hy.elim (fun h => hx.2.2 (R.close_keep (ha y h).1 (close_of_norm hn) hd))
      (fun h => ht' x y (.inr hx) h hx.2.1 (close_of_norm hn))
  intro x hx hl hr y hy
  rw [← he]
  apply le_of_not_gt
  intro hn
  exact (hf x hx.1 hx.2.1 hx.2.2 y (fun h => hy (.inr h)) (close_of_norm hn)).elim
    hl.not_gt hr.not_gt

theorem build (hs : 0 < s) (hd : 0 < d) (hu : d ≤ s) (he : d = gap q s/1000)
    (L P : Port s A C T) (hp : 6*ρ*s ≤ ‖L.p-P.p‖)
    (ha : ∀ x ∈ A, R.face (3*d) x ∧ Small s x)
    (ht : ∀ x ∈ T, x.im ≤ 10*s → ¬ R.face (-(3*d)) x)
    (hb : ∀ x ∈ C, R.face (-d) x → Small s x)
    (hac : Disjoint A C) (htc : Disjoint T C)
    (hf : ∀ x ∈ C, R.face (-d) x → ¬ R.face d x →
      ∀ y ∉ C, Close d x y → ‖x-L.p‖ < gap q s ∨ ‖x-P.p‖ < gap q s) :
    Nonempty (SlitData q s A C T) :=
  R.build_below (9*s) hs hd hu he L P hp
    (fun x hx => ⟨(ha x hx).1,(ha x hx).2,(abs_le.mp (ha x hx).2.2).2⟩)
    (fun x hx hi => ht x hx (by linarith only [hi]))
    (fun x hx h => ⟨hb x hx h,(abs_le.mp (hb x hx h).2).2⟩) hac htc hf

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
