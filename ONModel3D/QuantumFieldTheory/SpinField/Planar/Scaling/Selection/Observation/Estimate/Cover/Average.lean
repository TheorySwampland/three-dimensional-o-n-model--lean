module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Translate
import Mathlib.Tactic.Linarith

/-! Bounds for each translate in the average, including reference
pairs with arbitrarily small physical separation. The first and
second centers share the same large translation in that regime. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Sizes

open Critical

variable {n m : ℕ} {a : Spacing} {d : ℤ} {z w : Site} {s h K : ℝ} (u : Sizes a s h m)

include u

theorem shift_size (hw : w ∈ box m) :
    a.val * ‖w‖ ≤ h/128 := by
  have hu := u.room
  push_cast at hu
  linarith only [hu,u.fixed,mul_le_mul_of_nonneg_left (mem_box_norm.mp hw) a.property.le,
    show 0 < a.val from a.property]

theorem shift_reach (hz : z ∈ offsets a m (horizon a s) d) (hw : w ∈ box m) :
    a.val * ‖w‖ ≤ 2 * radius a d ∧ a.val * ‖z+w‖ ≤ 3 * radius a d := by
  have h₁ := (mem_offsets.mp hz).1
  have h₂ : (↑(m-1:ℕ):ℝ) < ‖z‖ :=
    lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp h₁).2)
  rw [Nat.cast_sub (by have := u.cells; omega),Nat.cast_one] at h₂
  have h₃ : ‖w‖ ≤ 2*‖z‖ := by
    linarith only [h₂,region_norm h₁,mem_box_norm.mp hw]
  have h₄ : a.val * ‖z‖ ≤ radius a d := (offset_bounds hz).1.trans (le_max_right ..)
  have h₅ : a.val * ‖w‖ ≤ 2 * radius a d := by
    linarith only [h₄,mul_le_mul_of_nonneg_left h₃ a.property.le]
  exact ⟨h₅,by linarith only [h₄,h₅,mul_le_mul_of_nonneg_left (norm_add_le z w) a.property.le]⟩

theorem word_shift {x : Fin n → Site}
    (p : Layout m (wordRadius a h) (horizon a s) x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s) d) (i : Fin n) (j : Fin 3) (hw : w ∈ box m) :
    |a.val * ((x i + z) j:ℝ) - Ward.flow a (wordRadius a h) x j (x i + z + w)| ≤
      (4096+12*(n:ℝ)) * (1+K/h) * radius a d := by
  have hh := u.positive.trans_le u.fixed
  have hK : 0 ≤ K := by
    have ht := (mul_nonneg a.property.le (norm_nonneg _)).trans (hx i)
    linarith only [ht]
  have hr : 0 < radius a d := lt_of_lt_of_le a.property (le_max_left ..)
  have hl : a.val * ‖z‖ ≤ radius a d := (offset_bounds hz).1.trans (le_max_right ..)
  have hN : 0 ≤ K/h := by positivity
  by_cases he : z + w ∈ box (wordRadius a h)
  · have hy : x i + z + w - x i ∈ box (wordRadius a h + 1) := by
      rw [add_assoc,add_sub_cancel_left]
      exact box_le (Nat.le_succ _) he
    exact (translate_inner hz (Ward.flow_near a p hy j)).trans
      (le_mul_of_one_le_left hr.le (one_le_mul_of_one_le_of_one_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (le_add_of_nonneg_right hN)))
  have ht : (wordRadius a h : ℝ) < ‖z+w‖ := lt_of_not_ge (mt mem_box_norm.mpr he)
  have hb : h ≤ 4 * radius a d := by
    linarith only [hl,u.word_bounds.1, u.shift_size hw,hh,
      mul_le_mul_of_nonneg_left ht.le a.property.le,
      mul_le_mul_of_nonneg_left (norm_add_le z w) a.property.le]
  have hc : K ≤ (K/h) * (4 * radius a d) :=
    (div_mul_cancel₀ K hh.ne').symm.le.trans (mul_le_mul_of_nonneg_left hb hN)
  refine (translate_bound hz (hx i) (flow_bound a _ j _ hx)).trans ?_
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [hc,mul_le_mul_of_nonneg_left hc hn,mul_nonneg hn hr.le,
    hr,mul_nonneg hN hr.le]

theorem pair_shift {x : Fin 2 → Site}
    (p : Layout m (pairRadius a h x) (horizon a s) x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s) d) (i : Fin 2) (j : Fin 3) (hw : w ∈ box m) :
    |a.val * ((x i + z) j:ℝ) -
      pairFlow a (wordRadius a h) (pairRadius a h x) x j (x i + z + w)| ≤
      (4096+12*(2:ℝ)) * (1+K/h) * radius a d := by
  have hh := u.positive.trans_le u.fixed
  have hK : 0 ≤ K := by
    have ht := (mul_nonneg a.property.le (norm_nonneg _)).trans (hx i)
    linarith only [ht]
  have hr : 0 < radius a d := lt_of_lt_of_le a.property (le_max_left ..)
  have hl : a.val * ‖z‖ ≤ radius a d := (offset_bounds hz).1.trans (le_max_right ..)
  have hN : 0 ≤ K/h := by positivity
  by_cases he : z + w ∈ box (pairRadius a h x)
  · have hy : x i + z + w - x i ∈ box (pairRadius a h x + 1) := by
      rw [add_assoc,add_sub_cancel_left]
      exact box_le (Nat.le_succ _) he
    have hv := pairFlow_near a p u.outer (min_le_left ..) (min_le_right ..) hy j
    exact (translate_inner hz hv).trans (le_mul_of_one_le_left hr.le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right hN)))
  rcases lt_or_ge (32 * ‖z+w‖) (wordRadius a h : ℝ) with ht|ht
  · have ha := translate_radial a
      (pairFlow a (wordRadius a h) (pairRadius a h x) x) (x i + z) w j
    rw [add_assoc] at ha
    have hb := tight_radial a (pairRadius a h x) i j (pair_tight p.wide he ht) ht
    obtain ⟨hw₁,hw₂⟩ := u.shift_reach hz hw
    rw [add_assoc]
    refine ha.trans ((add_le_add le_rfl hb).trans ?_)
    linarith only [hr,hw₁,hw₂,mul_nonneg hN hr.le]
  have hb : h ≤ 128 * radius a d := by
    linarith only [hl,u.word_bounds.1,u.shift_size hw,
      mul_le_mul_of_nonneg_left ht a.property.le,
      mul_le_mul_of_nonneg_left (norm_add_le z w) a.property.le]
  have hc : K ≤ (K/h) * (128 * radius a d) :=
    (div_mul_cancel₀ K hh.ne').symm.le.trans (mul_le_mul_of_nonneg_left hb hN)
  refine (translate_bound hz (hx i) (pair_flow_bound a _ _ j _ hx)).trans ?_
  linarith only [hc,hr,mul_nonneg hN hr.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Sizes
