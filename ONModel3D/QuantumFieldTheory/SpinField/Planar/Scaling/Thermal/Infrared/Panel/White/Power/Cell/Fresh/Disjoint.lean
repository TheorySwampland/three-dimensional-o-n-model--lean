module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Tactic.Linarith

/-! These enlarged boxes miss the retained true angles. Their
neighborhoods are pairwise disjoint on every subset of old answers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window
open Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {i : ℕ} {S J : Finset (Site × ℕ)} {p q : Site × ℕ}

theorem fresh_neighborhoods_disjoint (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hpos : 2 ≤ t.freshRadius i S p) :
    Disjoint (neighborhood (move p.1 (box (t.freshRadius i S p))))
      (neighborhood (move q.1 (box (t.freshRadius i S q)))) := by
  have h₁ := t.freshRadius_real_neighbor (i := i) (mem_erase.mpr ⟨hpq.symm, hq⟩)
  have h₂ := t.freshRadius_real_neighbor (i := i) (mem_erase.mpr ⟨hpq, hp⟩)
  rw [dist_comm q.1 p.1] at h₂
  have h₀ : (2:ℝ) ≤ t.freshRadius i S p := by exact_mod_cast hpos
  refine (disjoint_neighborhood_of_distance (s := t.freshRadius i S p)
    (r := t.freshRadius i S q+1) ?_).mono_right (Prediction.surround _ _)
  rw [Nat.cast_succ]
  linarith only [h₀, h₁, h₂]

variable {U W : Finset Site} (ω : t.Ω U) {a : ↥(t.B U)}

theorem fresh_disjoint_truth (hi : i < t.f) (hage : p.2 < i)
    (hW : ∀ y ∈ W, y ∈ t.child (location t.r ω a) i ∨ y ∉ t.parent (location t.r ω a) i)
    (hparent : p.1 ∈ t.parent (location t.r ω a) i)
    (hchild : p.1 ∉ t.child (location t.r ω a) i)
    (hp : ∃ b ∈ t.selected ω, location t.r ω b = p.1) :
    Disjoint W (move p.1 (box (t.freshRadius i S p))) := by
  obtain ⟨b,hb,he⟩ := hp
  refine disjoint_left.mpr fun y hy hy' => ?_
  have hd := (Bridge.in_cube.mp hy').trans (t.freshRadius_real_boundary (i := i) (S := S) (p := p))
  rw [← he] at hd
  have hσ : (0:ℝ) ≤ (t.r:ℝ)*N^(t.height i-t.σ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.size.base.le _)
  have hm := hd.trans (show (t.r:ℝ)*N^(t.height i-t.σ) ≤
      2*((t.r:ℝ)*N^(t.height i-t.σ)) by linarith only [hσ])
  rcases hW y hy with hy | hy
  · apply not_lt_of_ge hm
    exact t.outside_child_distance ω hi (by omega) hb (by rwa [he]) hy
  · have ht := sub_le_sub_right (t.height_mono (Nat.le_succ i)) t.σ
    have hmono := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.size.one ht)
        (Nat.cast_nonneg t.r)) (by norm_num : (0:ℝ) ≤ 2)
    exact (not_lt_of_ge (hm.trans hmono)) (t.exterior_distance ω hi hb (by rwa [he]) hy)

theorem fresh_boxes (hi : i < t.f) (hS : S ⊆ J) (hJ : Record.Separated t J)
    (hage : ∀ p ∈ J, p.2 < i)
    (hselected : ∀ p ∈ J, ∃ b ∈ t.selected ω, location t.r ω b = p.1)
    (hparent : ∀ p ∈ J, p.1 ∈ t.parent (location t.r ω a) i)
    (hchild : ∀ p ∈ J, p.1 ∉ t.child (location t.r ω a) i)
    (hW : ∀ y ∈ W, y ∈ t.child (location t.r ω a) i ∨ y ∉ t.parent (location t.r ω a) i) :
    (∀ p ∈ S, 2*t.length p.2 ≤ t.freshRadius i S p ∧
      t.freshRadius i S p ≤ R ∧ Disjoint W (move p.1 (box (t.freshRadius i S p)))) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Disjoint (neighborhood (move p.1 (box (t.freshRadius i S p))))
        (neighborhood (move q.1 (box (t.freshRadius i S q))))) := by
  have hrad (p : Site × ℕ) (hp : p ∈ S) : 2*t.length p.2 ≤ t.freshRadius i S p := by
    refine t.trial_le_freshRadius (hage p (hS hp)) fun q hq => ?_
    have hqJ := hS (mem_erase.mp hq).2
    obtain ⟨b,hb,he⟩ := hselected p (hS hp)
    obtain ⟨d,hd,he'⟩ := hselected q hqJ
    have hsep := hJ (hS hp) hqJ (mem_erase.mp hq).1.symm
    rw [← he, ← he'] at hsep ⊢
    exact t.old_pair_distance ω ((hage p (hS hp)).trans hi) ((hage q hqJ).trans hi) hb hd hsep
  refine ⟨?_, fun p hp q hq hne => t.fresh_neighborhoods_disjoint hp hq hne
    (le_trans (by have := t.length_pos p.2; omega) (hrad p hp))⟩
  intro p hp
  exact ⟨hrad p hp, t.freshRadius_le_row hi.le,
    t.fresh_disjoint_truth ω hi (hage p (hS hp)) hW
      (hparent p (hS hp)) (hchild p (hS hp)) (hselected p (hS hp))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
