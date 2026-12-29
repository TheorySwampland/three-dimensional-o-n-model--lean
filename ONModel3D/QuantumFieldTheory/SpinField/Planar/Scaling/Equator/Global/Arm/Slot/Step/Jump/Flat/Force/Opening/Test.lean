module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two rectangles after one record

A reading in the union of two rectangles can be tested in two
steps. Only finitely many eventual thresholds are used in any
fixed sampled frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Window.Pulse.Tube.Box (Bound)
open Finset

structure Panel where
  x : ℝ
  y : ℝ
  l : ℝ
  t : ℝ

def Panel.inside (p : Panel) := InRectangle p.x p.y p.l p.t
def Panel.out (p : Panel) := Outside p.x p.y p.l p.t

structure Panel.Fits (p : Panel) (r : ℝ) : Prop where
  width : 0 < p.l
  height : 0 < p.t
  bound : max p.l p.t ≤ 2*r

def budget (c κ : ℝ) := 2 * (c * (1 + 8/κ))

variable {Λ : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {c κ r d : ℝ} {p q : Panel}

def Ready (Λ : Finset Sweep.Site) (R : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (p q : Panel) (r κ c : ℝ) : Prop :=
  ∀ {Z A B : Finset Sweep.Site}, Z ⊆ Λ → A ⊆ Λ \ Z → B ⊆ Λ \ Z → Disjoint A B →
    (∀ i ∈ A, (p.inside (position ω i) ∧ q.out (κ*r/4) (position ω i)) ∨
      q.inside (position ω i)) →
    (∀ i ∈ B, p.out (κ*r/4) (position ω i) ∧ q.out (κ*r/4) (position ω i)) →
    info R Z A B ≤ budget c κ

theorem ready (hc : 0 ≤ c) (hk : 0 < κ) (hr : 0 < r) (hd : d ≤ κ*r/4)
    {S : Finset Sweep.Site → ℝ} (h : Box S Λ R) (hs : Bound Λ R ω c d)
    (hp : p.Fits r) (hq : q.Fits r) :
    ∀ᶠ n in atTop, Ready (Λ n) (R n) ω p q r κ c := by
  classical
  have hd' : 0 < κ*r/4 := by positivity
  have one {a : Panel} (ha : a.Fits r) : ∀ᶠ n in atTop,
      ∀ {Z A B : Finset Sweep.Site}, Z ⊆ Λ n → A ⊆ Λ n \ Z → B ⊆ Λ n \ Z → Disjoint A B →
        (∀ i ∈ A, a.inside (position ω i)) → (∀ i ∈ B, a.out (κ*r/4) (position ω i)) →
        info (R n) Z A B ≤ c * (1 + 8/κ) := by
    filter_upwards [hs a.x a.y a.l a.t _ ha.width.le ha.height.le
      (ha.width.trans_le (le_max_left _ _)) hd' hd] with n hn Z A B hz hA hB h₁ h₂ h₃
    refine (hn hz hA hB h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) hc)
    rw [div_le_div_iff₀ hd' hk]
    linarith only [mul_le_mul_of_nonneg_right ha.bound hk.le]
  filter_upwards [h.finite,one hp,one hq] with n hn h₁ h₂ Z A B hz hA hB hd' hu hv
  let P := A.filter (fun i => p.inside (position ω i) ∧ q.out (κ*r/4) (position ω i))
  have hp' : P ⊆ A := filter_subset _ _
  have hs' := hn.submodular Z hz
  have h₃ := h₁ hz (hp'.trans hA) hB (hd'.mono_left hp')
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (hv _ hi).1)
  have hq' (i) (hi : i ∈ A \ P) : q.inside (position ω i) := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact (hu i hi).resolve_left fun hh => hj (mem_filter.mpr ⟨hi,hh⟩)
  have h₄ := h₂ hz (show A \ P ⊆ Λ n \ Z from sdiff_subset.trans hA)
    (union_subset (hp'.trans hA) hB) (show Disjoint (A \ P) (P ∪ B) by grind [Finset.disjoint_left])
    hq' (by
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).2.2
      exact (hv _ h).2)
  rw [union_comm P B] at h₄
  have h₅ : cmi (R n Z) B (∅ ∪ P) (A \ P) ≤ cmi (R n Z) (B ∪ P) ∅ (A \ P) := by
    have he := cmi_chain (R n Z) (A \ P) ∅ P B
    rw [cmi_symm (R n Z) B,cmi_symm (R n Z) (B ∪ P),union_comm B P,he]
    exact le_add_of_nonneg_left (hs'.cmi_nonneg_of_disjoint disjoint_sdiff_self_left)
  rw [info,cmi_symm,← union_sdiff_of_subset hp',cmi_chain]
  rw [budget,two_mul]
  exact add_le_add ((cmi_symm ..).le.trans h₃) (h₅.trans ((cmi_symm ..).le.trans h₄))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end
