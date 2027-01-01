module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Different axes stay separated by a fixed fraction of the target radius independently of their levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

theorem coordinate (hd : Axis d) (he : Axis e) (hne : d ≠ e)
    (ha : b/30 ≤ a) (hs : b/30 ≤ s) :
    b/5 ≤ ‖a • d - s • e‖ := by
  have hr := le_trans (le_abs_self _) (Complex.abs_re_le_norm (a • d-s • e))
  have hi := le_trans (le_abs_self _) (Complex.abs_im_le_norm (a • d-s • e))
  have hr' := le_trans (neg_le_abs _) (Complex.abs_re_le_norm (a • d-s • e))
  have hi' := le_trans (neg_le_abs _) (Complex.abs_im_le_norm (a • d-s • e))
  rcases hd with rfl|rfl|rfl <;> rcases he with rfl|rfl|rfl <;>
    norm_num at hne <;>
    norm_num [Complex.smul_re,Complex.smul_im] at hr hi hr' hi' ⊢ <;>
    linarith only [hr,hi,hr',hi',ha,hs]

theorem separate (hb : 0 < b) (hd : Axis d) (he : Axis e) (hne : d ≠ e)
    (hr : r ∈ band b) (ht : t ∈ band b) (c : ℂ) (σ : Bool) :
    b/5 ≤ dist (frame c b σ d r) (frame c b σ e t) := by
  rw [Prod.dist_eq]
  refine le_max_of_le_left ?_
  cases σ
  · change b/5 ≤ dist (c+delta b d) (c+delta b e)
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    exact coordinate hd he hne (by linarith only [hb]) (by linarith only [hb])
  change b/5 ≤ dist (c-weight b d r • delta b d) (c-weight b e t • delta b e)
  rw [dist_eq_norm,sub_sub_sub_cancel_left,delta,delta,smul_smul,smul_smul]
  exact coordinate he hd hne.symm
    (by linarith only [mul_le_mul_of_nonneg_right (weight_size hb he ht).1 hb.le])
    (by linarith only [mul_le_mul_of_nonneg_right (weight_size hb hd hr).1 hb.le])

theorem band_range (hb : 0 < b) (hl : b < 2) (ht : t ∈ band b) :
    t ∈ Ioc (0:ℝ) 12 := by
  have he := ht.2
  unfold upper at he
  exact ⟨positive hb ht,by linarith only [he,hl]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
