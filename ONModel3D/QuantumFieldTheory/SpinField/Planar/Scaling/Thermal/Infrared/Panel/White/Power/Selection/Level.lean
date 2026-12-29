module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Mask
import Mathlib.Tactic.Linarith

/-! Process the active blocks in a fixed level using one common mask.
A block is charged by its own actual cost, while failure of the mask
is paid once for the complete level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory
open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

variable {i : ℕ} {G : Set (t.Stops U)} {F : t.Reading U} {J : ℝ}
    {e : ↥(t.B U) → t.Stops U → ℝ} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

def work (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (F : t.Reading U) := ∫ z, t.masked ω i S G F z ∂t.exits U

private theorem charge (hi : i < t.f) (hb : b ∈ t.selected ω)
    (he : ∀ b z, 0 ≤ e b z) (hc : t.Local ω i G F e) (z : t.Stops U) :
    t.survival i * G.indicator (e b) (Function.update z b ⟨i,by omega⟩) ≤
      ∫ j, e b (Function.update z b j) ∂t.firstExit.toMeasure := by
  let T := {j : t.StopIndex | i ≤ j.val}
  let y := Function.update z b (⟨i,by omega⟩ : t.StopIndex)
  have hy : (y b).val = i := by simp [y]
  rw [← t.firstExit_tail hi.le,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator (Set.to_countable T).measurableSet]
  refine integral_mono .of_finite .of_finite fun j => ?_
  by_cases hj : j ∈ T
  · rw [Set.indicator_of_mem hj]
    have hh := hc.tail b hb y hy.ge j hj
    unfold y at hh
    rw [Function.update_idem] at hh
    rw [hh]
    by_cases h : y ∈ G
    · exact (Set.indicator_of_mem h _).le
    exact (Set.indicator_of_notMem h _).le.trans (he b _)
  rw [Set.indicator_of_notMem hj]
  exact he b _

theorem one_block (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (he : ∀ b z, 0 ≤ e b z)
    (hc : t.Local ω i G F e) :
    t.work ω i S G F ≤ t.work ω i (insert b S) G F + ∫ z, e b z ∂t.exits U := by
  have h (z : t.Stops U) := (t.paid ω hi hg hs hb hu hc z).trans
    (add_le_add le_rfl (t.charge ω hi hb he hc z))
  have hm := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite h
  rw [integral_add .of_finite .of_finite,t.redraw_exit b (t.masked ω i S G F),
    t.redraw_exit b (t.masked ω i (insert b S) G F),t.redraw_exit b (e b)] at hm
  exact hm

theorem update_set (hi : i < t.f) (hg : t.Adapted i G) (he : ∀ b z, 0 ≤ e b z)
    (hc : t.Local ω i G F e) (hs : S ⊆ t.selected ω) :
    t.work ω i ∅ G F ≤ t.work ω i S G F + ∑ b ∈ S, ∫ z, e b z ∂t.exits U := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    obtain ⟨hb',hs⟩ := insert_subset_iff.mp hs
    refine (ih hs).trans ?_
    rw [sum_insert hb,← add_assoc]
    exact add_le_add (t.one_block ω hi hg hs hb' hb he hc) le_rfl

private theorem start_le (h : ∀ z, F ω i ∅ z ≤ J) :
    (∫ z, F ω i ∅ z ∂t.exits U) ≤ t.work ω i ∅ G F + (t.exits U).real Gᶜ * J := by
  have hp (z : t.Stops U) : F ω i ∅ z ≤
      t.masked ω i ∅ G F z + Gᶜ.indicator (fun _ => J) z := by
    unfold masked
    by_cases hz : z ∈ G
    · rw [Set.indicator_of_mem hz,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),add_zero]
    rw [Set.indicator_of_notMem hz,Set.indicator_of_mem hz,zero_add]
    exact h z
  have hh := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite hp
  rw [integral_add .of_finite .of_finite,
    integral_indicator (Set.to_countable Gᶜ).measurableSet,setIntegral_const,smul_eq_mul] at hh
  exact hh

private theorem finish_le (h : ∀ z, 0 ≤ F ω i (t.selected ω) z) :
    t.work ω i (t.selected ω) G F ≤ ∫ z, F ω i (t.selected ω) z ∂t.exits U := by
  refine integral_mono .of_finite .of_finite fun z => ?_
  unfold masked
  by_cases hz : z ∈ G
  · rw [Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem hz]
  exact h z

theorem level (hi : i < t.f) (hg : t.Adapted i G) (he : ∀ b z, 0 ≤ e b z)
    (hc : t.Local ω i G F e) (h₀ : ∀ z, F ω i ∅ z ≤ J)
    (h₁ : ∀ z, 0 ≤ F ω i (t.selected ω) z) :
    (∫ z, F ω i ∅ z ∂t.exits U) ≤
      (∫ z, F ω i (t.selected ω) z ∂t.exits U) +
      (t.exits U).real Gᶜ * J + ∑ b ∈ t.selected ω, ∫ z, e b z ∂t.exits U := by
  linarith only [t.start_le ω (G := G) h₀,t.update_set ω hi hg he hc (Subset.refl _),
    t.finish_le ω (G := G) h₁]

theorem next (hi : i < t.f) (hg : t.Adapted i G) (he : ∀ b z, 0 ≤ e b z)
    (hc : t.Local ω i G F e) (h₀ : ∀ z, F ω i ∅ z ≤ J)
    (h₁ : ∀ z, 0 ≤ F ω i (t.selected ω) z)
    (hstep : ∀ z, F ω i (t.selected ω) z = F ω (i+1) ∅ z) :
    (∫ z, F ω i ∅ z ∂t.exits U) ≤
      (∫ z, F ω (i+1) ∅ z ∂t.exits U) +
      (t.exits U).real Gᶜ * J + ∑ b ∈ t.selected ω, ∫ z, e b z ∂t.exits U := by
  simpa only [hstep] using t.level ω hi hg he hc h₀ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
