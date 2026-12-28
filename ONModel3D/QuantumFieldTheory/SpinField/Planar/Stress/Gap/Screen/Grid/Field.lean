module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror

/-! # Fields on separated blocks in a finite annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

variable {δ t : ℝ}

open Classical

def bias (L : ℕ) (δ : ℝ) (S : Finset Site) (x : Site) :=
  if active L S x then δ else 0

def full (R : ℕ) (δ : ℝ) (x : Site) :=
  if x ∈ Pressure.middle R then δ else 0

def ends (R : ℕ) (t : ℝ) := Positive.u R t + Positive.v R t

theorem bias_nonneg (hδ : 0 ≤ δ) (L : ℕ) (S : Finset Site) : 0 ≤ bias L δ S :=
  fun _ => ite_nonneg hδ le_rfl

theorem bias_le (hδ : 0 ≤ δ) (L : ℕ) (S : Finset Site) (x : Site) : bias L δ S x ≤ δ := by
  unfold bias
  split <;> first | exact le_rfl | exact hδ

theorem u_nonneg (ht : 0 ≤ t) (R : ℕ) : 0 ≤ Positive.u R t := fun _ => ite_nonneg ht le_rfl

theorem v_nonneg (ht : 0 ≤ t) (R : ℕ) : 0 ≤ Positive.v R t := fun _ => ite_nonneg ht le_rfl

theorem ends_nonneg (ht : 0 ≤ t) (R : ℕ) : 0 ≤ ends R t :=
  add_nonneg (u_nonneg ht R) (v_nonneg ht R)

theorem edit_le (hδ : 0 ≤ δ) (h : x ∉ move (center L j) (box L)) :
    bias L δ (Blocks.edit neighbors j S) x ≤ bias L δ S x := by
  by_cases hx : active L (Blocks.edit neighbors j S) x
  · obtain ⟨i, hi, hi'⟩ := hx
    have he : i ≠ j := fun he => h (he ▸ hi')
    have h₁ := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hi).resolve_left he)).1
    exact (bias_le hδ _ _ _).trans_eq (ite_eq_left (show active L S x from ⟨i,h₁,hi'⟩)).symm
  · rw [bias, ite_eq_right hx]
    exact bias_nonneg hδ L S x

theorem middle_norm :
    x ∈ Pressure.middle R ↔ 2 * (R:ℝ) < ‖x‖ ∧ ‖x‖ ≤ 6 * (R:ℝ) := by
  rw [Pressure.middle, Finset.mem_sdiff, mem_box_norm, mem_box_norm, not_le, and_comm]
  push_cast
  rfl

theorem site_middle (hL : 0 < L) (hR : 64*L ≤ R) (hj : j ∈ sites R L)
    (hx : x ∈ move (center L j) (box (8*L))) : x ∈ Pressure.middle R := by
  have hd := mem_move_box.mp hx
  rw [dist_eq_norm, Nat.cast_mul, Nat.cast_ofNat] at hd
  have hr : 64 * (L:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp ((abs_norm_sub_norm_le x (center L j)).trans hd)
  obtain ⟨hj₁,hj₂⟩ := norm_site hL hj
  have : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [middle_norm]
  constructor <;> linarith

theorem ends_zero (t : ℝ) (hx : x ∈ Pressure.middle R) : ends R t x = 0 := by
  obtain ⟨hl, hu⟩ := middle_norm.mp hx
  have hh : x ∉ Pressure.inner R := fun h =>
    hl.not_ge ((mem_box_norm.mp (Finset.mem_inter.mp h).1).trans (by linarith))
  have hg : x ∉ Pressure.seam R := by
    intro h
    have he := Thin.wall_norm h
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    linarith [norm_nonneg x]
  simp only [ends, Positive.u, Positive.v, Pi.add_apply, ite_eq_right hh, ite_eq_right hg, add_zero]

theorem local_le (hL : 0 < L) (hR : 64*L ≤ R) (hj : j ∈ sites R L)
    (hδ : 0 ≤ δ) (S : Finset Site) (t : ℝ) :
    ∀ y ∈ move (center L j) (box (8*L)), (ends R t + bias L δ S) y ≤ δ := by
  intro y hy
  rw [Pi.add_apply, ends_zero _ (site_middle hL hR hj hy), zero_add]
  exact bias_le hδ _ _ _

theorem active_middle (hL : 0 < L) (hR : 64*L ≤ R) (hS : S ∈ states R L)
    (hx : active L S x) : x ∈ Pressure.middle R := by
  obtain ⟨j, hj, hx⟩ := hx
  apply site_middle hL hR ((Blocks.mem_family.mp hS).1 hj)
  exact mem_move_box.mpr ((mem_move_box.mp hx).trans (Nat.cast_le.mpr (by omega)))

theorem bias_support (hL : 0 < L) (hR : 64*L ≤ R) (hS : S ∈ states R L)
    (δ : ℝ) : ∀ x ∉ Pressure.middle R, bias L δ S x = 0 :=
  fun _ h => ite_eq_right (mt (active_middle hL hR hS) h)

theorem bias_full (hL : 0 < L) (hR : 64*L ≤ R) (hS : S ∈ states R L)
    (hδ : 0 ≤ δ) : bias L δ S ≤ full R δ := by
  intro x
  by_cases hx : x ∈ Pressure.middle R
  · rw [full, ite_eq_left hx]
    exact bias_le hδ _ _ _
  · rw [bias_support hL hR hS _ x hx, full, ite_eq_right hx]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
