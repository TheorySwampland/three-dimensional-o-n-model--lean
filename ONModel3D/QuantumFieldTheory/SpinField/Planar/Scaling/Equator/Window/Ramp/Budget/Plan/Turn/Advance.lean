module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Redraw
import Mathlib.Tactic.Linarith

/-! Sum the local charges at a fixed level. The validity test is shared
by all updates at that level, so its failure is paid for only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy
open Trial.Magnetic (Entry)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    {i : ℕ} {H : Finset Entry → ℝ} {P D : Finset Entry} {e J : ℝ}
    {G : Set (t.Stops U)} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

def work (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (G : Set (t.Stops U))
    (H : Finset Entry → ℝ) (P D : Finset Entry) :=
  ∫ z, t.masked ω i S G H P D z ∂t.exits U

theorem one_block (hi : i < t.f) (hg : t.Adapted i G) (hs : S ⊆ t.selected ω)
    (hb : b ∈ t.selected ω) (hu : b ∉ S) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) :
    t.work ω i S G H P D ≤ t.work ω i (insert b S) G H P D + t.survival i * e := by
  have h := t.compare ω hi hg hs hb hu he hc
  have hm := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite h
  rw [integral_add .of_finite .of_finite,integral_const,probReal_univ,one_smul,
    t.redraw_exit b (t.masked ω i S G H P D),
    t.redraw_exit b (t.masked ω i (insert b S) G H P D)] at hm
  exact hm

theorem update_set (hi : i < t.f) (hg : t.Adapted i G) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e) (hs : S ⊆ t.selected ω) :
    t.work ω i ∅ G H P D ≤ t.work ω i S G H P D + S.card * (t.survival i * e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    obtain ⟨hb',hs⟩ := insert_subset_iff.mp hs
    refine (ih hs).trans ?_
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one]
    linarith only [t.one_block ω hi hg hs hb' hb he hc]

def value (ω : t.Ω U) (H : Finset Entry → ℝ) (P D : Finset Entry)
    (i : ℕ) (z : t.Stops U) := cmi H P D (t.stage ω i ∅ z)

private theorem start_le (h : ∀ z, t.value ω H P D i z ≤ J) :
    (∫ z, t.value ω H P D i z ∂t.exits U) ≤
      t.work ω i ∅ G H P D + (t.exits U).real Gᶜ * J := by
  have hp (z : t.Stops U) : t.value ω H P D i z ≤
      t.masked ω i ∅ G H P D z + Gᶜ.indicator (fun _ => J) z := by
    unfold masked
    by_cases hz : z ∈ G
    · rw [Set.indicator_of_mem hz,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),add_zero]
      exact le_rfl
    rw [Set.indicator_of_notMem hz,Set.indicator_of_mem hz,zero_add]
    exact h z
  have hh := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite hp
  rw [integral_add .of_finite .of_finite,
    integral_indicator (Set.to_countable Gᶜ).measurableSet,setIntegral_const,smul_eq_mul] at hh
  exact hh

private theorem finish_le (h : ∀ z, 0 ≤ t.value ω H P D (i+1) z) :
    t.work ω i (t.selected ω) G H P D ≤ ∫ z, t.value ω H P D (i+1) z ∂t.exits U := by
  refine integral_mono .of_finite .of_finite (fun z => ?_)
  unfold masked
  by_cases hz : z ∈ G
  · rw [Set.indicator_of_mem hz,t.advance]
    exact le_rfl
  rw [Set.indicator_of_notMem hz]
  exact h z

theorem level (hi : i < t.f) (hg : t.Adapted i G) (he : 0 ≤ e)
    (hc : t.Local ω i G H P D e)
    (h₀ : ∀ z, t.value ω H P D i z ≤ J) (h₁ : ∀ z, 0 ≤ t.value ω H P D (i+1) z) :
    (∫ z, t.value ω H P D i z ∂t.exits U) ≤
      (∫ z, t.value ω H P D (i+1) z ∂t.exits U) +
      (t.exits U).real Gᶜ * J + ((t.B U).card:ℝ) * t.survival i * e := by
  have h : ((t.selected ω).card:ℝ) ≤ (t.B U).card := by
    exact_mod_cast (card_le_univ (t.selected ω)).trans_eq (Fintype.card_coe _)
  have ht := mul_le_mul_of_nonneg_right h (mul_nonneg (t.survival_pos i).le he)
  linarith only [ht,t.start_le ω (G := G) h₀,t.update_set ω hi hg he hc (Subset.refl _),
    t.finish_le ω (G := G) h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
