module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Split
import Mathlib.Tactic.Linarith

/-! At the current height the validity mask may inspect the past and
the current survivor set. It cannot see which candidate survives the
next step. The charge may vary across the actual histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory
open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

def selected (ω : t.Ω U) := Geometry.kept t.r (t.V U) ω

def Adapted (i : ℕ) (G : Set (t.Stops U)) : Prop :=
  ∀ z z' : t.Stops U, (∀ j ≤ i, t.alive j z = t.alive j z') → (z ∈ G ↔ z' ∈ G)

abbrev Reading (U : Finset Site) :=
  t.Ω U → ℕ → Finset ↥(t.B U) → t.Stops U → ℝ

def masked (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (F : t.Reading U) (z : t.Stops U) :=
  G.indicator (F ω i S) z

structure Local (ω : t.Ω U) (i : ℕ) (G : Set (t.Stops U)) (F : t.Reading U)
    (e : ↥(t.B U) → t.Stops U → ℝ) : Prop where
  early : ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S → ∀ z : t.Stops U,
    (z b).val < i → F ω i S z = F ω i (insert b S) z
  before : ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S → ∀ z : t.Stops U,
    i ≤ (z b).val → ∀ j : t.StopIndex, i ≤ j.val →
      F ω i S (Function.update z b j) = F ω i S z
  after : ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S → ∀ z : t.Stops U,
    i < (z b).val → ∀ j : t.StopIndex, i < j.val →
      F ω i (insert b S) (Function.update z b j) = F ω i (insert b S) z
  tail : ∀ b ∈ t.selected ω, ∀ z : t.Stops U, i ≤ (z b).val →
    ∀ j : t.StopIndex, i ≤ j.val → e b (Function.update z b j) = e b z
  branch : ∀ S ⊆ t.selected ω, ∀ b ∈ t.selected ω, b ∉ S → ∀ z ∈ G, (z b).val = i →
    ∀ j : t.StopIndex, i < j.val →
      F ω i S z ≤ (1 - t.continuation i) * F ω i (insert b S) z +
        t.continuation i * F ω i (insert b S) (Function.update z b j) + e b z

variable {i : ℕ} {G : Set (t.Stops U)} {F : t.Reading U}
    {e : ↥(t.B U) → t.Stops U → ℝ} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem current (hg : t.Adapted i G) (b : ↥(t.B U)) (z : t.Stops U)
    {j l : t.StopIndex} (hj : i ≤ j.val) (hl : i ≤ l.val) :
    Function.update z b j ∈ G ↔ Function.update z b l ∈ G := by
  refine hg _ _ fun n hn => ?_
  ext a
  rw [mem_alive,mem_alive]
  by_cases he : a = b
  · subst a
    rw [Function.update_self,Function.update_self]
    exact iff_of_true (hn.trans hj) (hn.trans hl)
  rw [Function.update_of_ne he,Function.update_of_ne he]

theorem paid (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (hc : t.Local ω i G F e) (z : t.Stops U) :
    (∫ j, t.masked ω i S G F (Function.update z b j) ∂t.firstExit.toMeasure) ≤
      (∫ j, t.masked ω i (insert b S) G F (Function.update z b j) ∂t.firstExit.toMeasure) +
      t.survival i * G.indicator (e b) (Function.update z b ⟨i,by omega⟩) := by
  let j₀ : t.StopIndex := ⟨i,by omega⟩
  let j₁ : t.StopIndex := ⟨i+1,by omega⟩
  let g := Function.update z b
  have hz₀ : (g j₀ b).val = i := by simp [g,j₀]
  have hz₁ : i < (g j₁ b).val := by simp [g,j₁]
  have hm (j : t.StopIndex) (hj : i ≤ j.val) (H : t.Stops U → ℝ) :
      G.indicator H (g j) = G.indicator (fun _ => H (g j)) (g j₀) := by
    have hh := t.current hg b z hj (l := j₀) le_rfl
    by_cases h : g j₀ ∈ G
    · rw [Set.indicator_of_mem (hh.mpr h),Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem (mt hh.mp h),Set.indicator_of_notMem h]
  refine t.split hi _ _ (u := G.indicator (F ω i S) (g j₀))
    (v := G.indicator (F ω i (insert b S)) (g j₀))
    (w := G.indicator (F ω i (insert b S)) (g j₁)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    unfold masked
    by_cases hz : Function.update z b j ∈ G
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact hc.early S hs b hb hu _ (by rw [Function.update_self]; exact hj)
    rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
  · intro j hj
    change G.indicator _ (g j) = _
    rw [hm j hj]
    have ha := hc.before S hs b hb hu (g j₀) hz₀.ge j hj
    rw [show g j₀ = Function.update z b j₀ from rfl,Function.update_idem] at ha
    rw [show F ω i S (g j) = F ω i S (g j₀) from ha]
    rfl
  · intro j hj
    have heq : j = j₀ := Fin.ext hj
    subst j
    rfl
  · intro j hj
    change G.indicator _ (g j) = _
    rw [hm j hj.le,hm j₁ (Nat.le_succ i)]
    have ha := hc.after S hs b hb hu (g j₁) hz₁ j hj
    rw [show g j₁ = Function.update z b j₁ from rfl,Function.update_idem] at ha
    rw [show F ω i (insert b S) (g j) = F ω i (insert b S) (g j₁) from ha]
  rw [hm j₁ (Nat.le_succ i)]
  by_cases hz : g j₀ ∈ G
  · have h := hc.branch S hs b hb hu (g j₀) hz hz₀ j₁ (Nat.lt_succ_self i)
    rw [show g j₀ = Function.update z b j₀ from rfl,Function.update_idem] at h
    change _ ≤ _ + G.indicator (e b) (g j₀)
    simp only [Set.indicator_of_mem hz]
    exact h
  change _ ≤ _ + G.indicator (e b) (g j₀)
  simp only [Set.indicator_of_notMem hz,mul_zero,add_zero,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
