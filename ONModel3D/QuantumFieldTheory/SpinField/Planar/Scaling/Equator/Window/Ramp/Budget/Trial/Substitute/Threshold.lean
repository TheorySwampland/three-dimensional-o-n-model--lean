module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Choose moment orders from the profile margin and the trial amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open Filter Finset
open Plan.Scale (sigma margin)
open Plan.Row (B Estimates)
open Magnetic (Tag)
open Magnetic.Signs (price interaction)
open Magnetic.Signs.Tail (rate Small)
open Magnetic.Joint
variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Tag}
    {D : Finset White.Tag} {j : Tag} {m : Tag → ℝ} {c : Copies X D 1}

def rowConstant (H : ℝ) (r : ℕ) := 100 * (1 + 2 * price r)^2 * (1 + |H|)

def decay (α h : ℝ) := min (sigma α h / 2) (margin α / 512)

structure Order (α h H N : ℝ) (r q : ℕ) : Prop where
  large : 6 ≤ N
  bound : Shell.Allowance.Bound (margin α / 4096) (margin α / 512)
    4 (decay α h) N (rowConstant H r) r q 50

/-- A common threshold for the two dyadic moments and all row
bounds at a given width. -/
def Threshold (α h H N : ℝ) : Prop := ∃ r q, Order α h H N r q

theorem rowConstant_one (H : ℝ) (r : ℕ) : 1 ≤ rowConstant H r := by
  have hu := Magnetic.Signs.price_pos r
  unfold rowConstant
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [hu]))) (le_add_of_nonneg_right (abs_nonneg H))

theorem eventually_threshold (ha : 0 < α) (hh : 0 < h) (H : ℝ) :
    ∀ᶠ N : ℝ in atTop, Threshold α h H N := by
  have hm := Plan.Scale.margin_pos ha
  have hs : 0 < sigma α h := by unfold sigma Plan.Scale.zeta Plan.Scale.epsilon; positivity
  obtain ⟨r,hr⟩ := Shell.Allowance.select
    (by linarith only [hm] : 2 * (margin α / 4096) < margin α / 512)
    (show 0 < decay α h from lt_min (by positivity) (by positivity)) 4 50
  filter_upwards [eventually_ge_atTop 6,
    hr (rowConstant H r) (zero_le_one.trans (rowConstant_one H r))] with N hn h
  obtain ⟨q,hq⟩ := h
  exact ⟨r,q,hn,hq⟩

namespace Order

variable (t : Order α h H N r q)
include t

theorem one : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 6).trans t.large

theorem pos : 0 < N := zero_lt_one.trans_le t.one

theorem two : (1:ℝ) ≤ q := by exact_mod_cast ((by decide : 1 ≤ 2).trans t.bound.degree)

theorem lower : 0 ≤ rowConstant H r * N^(-decay α h) :=
  mul_nonneg (zero_le_one.trans (rowConstant_one H r)) (Real.rpow_nonneg t.pos.le _)

theorem tiny : rowConstant H r * N^(-decay α h) ≤ 1/1024 :=
  le_trans (le_mul_of_one_le_left t.lower t.two) (t.bound.diagonal _ le_rfl)

theorem compare {δ : ℝ} (hd : decay α h ≤ δ) :
    rowConstant H r * N^(-δ) ≤ rowConstant H r * N^(-decay α h) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.one (neg_le_neg hd))
    (zero_le_one.trans (rowConstant_one H r))

theorem charge {L : Finset Tag} (hc : (L.card : ℝ) ≤ N^4) :
    6 * allowance (N^(-(margin α / 4096))) (rowConstant H r * N^(-(margin α / 512)))
      r L q ≤ 1/N^49 := by
  have hn := t.pos
  have hd := zero_lt_one.trans_le (rowConstant_one H r)
  have hv : 1 / N^(-(margin α / 4096)) ≤ rowConstant H r * N^(margin α / 4096) := by
    rw [Real.rpow_neg t.pos.le,div_inv_eq_mul,one_mul]
    exact le_mul_of_one_le_left (Real.rpow_nonneg t.pos.le _) (rowConstant_one H r)
  have hx : (L.card:ℝ) ≤ N^(4:ℝ) := by simpa using hc
  have hp := t.bound.price L hx (by positivity) hv (by positivity)
    (le_refl (rowConstant H r * N^(-(margin α / 512))))
  refine (mul_le_mul t.large hp (allowance_nonneg (by positivity) (by positivity) _ _ _) t.pos.le).trans_eq ?_
  field_simp

end Order

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
