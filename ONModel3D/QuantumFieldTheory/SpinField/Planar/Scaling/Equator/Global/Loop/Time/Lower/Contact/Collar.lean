module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Bound

/-! Measured collars and separated roofs for sampled planar windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard
open Plane (layer sample place)
open scoped Classical

/-- Measure all other sites within distance d of the target patch. -/
def collar (n : ℕ) (ω : Circle × ℂ) (d : ℝ) (A : Finset Sweep.Site) : Finset Sweep.Site :=
  (layer n).filter fun i => i ∉ A ∧ ∃ a ∈ A, ‖position ω i - position ω a‖ ≤ d

theorem collar_subset (n : ℕ) (ω : Circle × ℂ) (d : ℝ) (A : Finset Sweep.Site) :
    collar n ω d A ⊆ layer n := Finset.filter_subset _ _

theorem target_subset_sdiff {n : ℕ} {ω : Circle × ℂ} {d : ℝ} {A : Finset Sweep.Site}
    (hA : A ⊆ layer n) : A ⊆ layer n \ collar n ω d A := by
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨hA hi, fun hj => (Finset.mem_filter.mp hj).2.1 hi⟩

theorem near_target {n : ℕ} {ω : Circle × ℂ} {d : ℝ} {A : Finset Sweep.Site}
    {i a : Sweep.Site} (hi : i ∈ layer n) (ha : a ∈ A) (hd : ‖position ω i - position ω a‖ ≤ d) :
    i ∈ collar n ω d A ∪ A := by
  by_cases hs : i ∈ A
  · exact Finset.mem_union_right _ hs
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hs, a, ha, hd⟩)

/-- The upper half of the separating surface. An empty target needs no roof. -/
def collarRoof (n : ℕ) (A : Finset Sweep.Site) (d : ℝ) : Finset QFTModel.ONModel3D.Site :=
  if A.Nonempty then shell n A (d/2) else ∅

theorem collar_cut {n : ℕ} {ω : Circle × ℂ} {d : ℝ} {A : Finset Sweep.Site}
    (hA : A ⊆ layer n) (hd : 4 ≤ d) :
    Prior.Cut n (collar n ω d A) A (layer n \ (collar n ω d A ∪ A)) (collarRoof n A d) := by
  have h := roof (collar_subset n ω d A) (target_subset_sdiff hA)
    (show 2 ≤ d/2 by linarith only [hd]) fun i hi a ha h =>
      near_target hi ha ((position_le ω i a).trans (h.trans_eq (by ring)))
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · simp only [collarRoof,Finset.not_nonempty_empty,ite_false]
    exact { h with
      inside := Finset.empty_subset _
      positive := fun _ hi => (Finset.notMem_empty _ hi).elim
      separates := fun a ha => (Finset.notMem_empty a ha).elim }
  simpa [collarRoof,hA'] using h

theorem collars_separated {n : ℕ} {ω : Circle × ℂ} {d D : ℝ} {A B : Finset Sweep.Site}
    (hd : 0 ≤ d) (hAB : ∀ a ∈ A, ∀ b ∈ B, D + 2*d ≤ ‖position ω a - position ω b‖)
    {i j : Sweep.Site} (hi : i ∈ collar n ω d A ∪ A) (hj : j ∈ collar n ω d B ∪ B) :
    D ≤ ‖position ω i - position ω j‖ := by
  have close {x : Sweep.Site} {S : Finset Sweep.Site} (h : x ∈ collar n ω d S ∪ S) :
      ∃ a ∈ S, ‖position ω x - position ω a‖ ≤ d := by
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2.2
    exact ⟨x,h,by simpa only [sub_self,norm_zero] using hd⟩
  obtain ⟨a,ha,hi⟩ := close hi
  obtain ⟨b,hb,hj⟩ := close hj
  have h₁ := dist_triangle (position ω a) (position ω i) (position ω b)
  have h₂ := dist_triangle (position ω i) (position ω j) (position ω b)
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (position ω a) (position ω i)] at h₁
  linarith only [hAB a ha b hb,hi,hj,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
