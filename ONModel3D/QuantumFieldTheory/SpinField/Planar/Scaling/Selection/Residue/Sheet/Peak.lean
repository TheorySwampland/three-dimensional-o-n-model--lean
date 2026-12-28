module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discounted distances in a logarithmic window. A maximizer and
the original index both admit the square-root input to the local
comparison, with the scale chosen separately at each location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet

open Real Set

def offset (γ : ℝ) (j : ℤ) : ℝ := γ * (j.natAbs : ℝ)

def span (a : ℝ) : ℝ := 2 * (1 - log a)

structure Window (d : ℤ → ℝ) (γ a e : ℝ) : Prop where
  discount : 0 < γ
  positive : 0 < a
  floor : a ≤ e
  small : e ≤ exp (-1)
  bound : ∀ j, offset γ j ≤ span a → 0 ≤ d j ∧ d j ≤ e

/-- A location and distance scale at which the comparison can be
used. The number of nearby layers grows with log(1/H). -/
structure Admissible (d : ℤ → ℝ) (γ a e : ℝ) (j : ℤ) (H : ℝ) : Prop where
  floor : a ≤ H
  upper : H ≤ e
  inner : offset γ j ≤ -log a
  near : ∀ l, 4 * offset γ l ≤ 1 - log H → d (j+l) ≤ √H

structure Peak (d : ℤ → ℝ) (γ a e p : ℝ) (j : ℤ) : Prop extends Window d γ a e where
  mem : offset γ j ≤ span a
  value : p = max a (exp (-offset γ j) * d j)
  maximal : ∀ l, offset γ l ≤ span a → exp (-offset γ l) * d l ≤ p

variable {γ a e H p : ℝ} {d : ℤ → ℝ} {j : ℤ}

theorem offset_nonneg (hγ : 0 ≤ γ) (j : ℤ) : 0 ≤ offset γ j :=
  mul_nonneg hγ (Nat.cast_nonneg _)

theorem offset_add (hγ : 0 ≤ γ) (j l : ℤ) :
    offset γ (j+l) ≤ offset γ j + offset γ l := by
  unfold offset
  rw [← mul_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Int.natAbs_add_le j l)) hγ

theorem Window.log_small (h : Window d γ a e) (hl : a ≤ H) (hu : H ≤ e) : log H ≤ -1 :=
  (log_le_iff_le_exp (h.positive.trans_le hl)).mpr (hu.trans h.small)

theorem Window.peak (h : Window d γ a e) : ∃ p j, Peak d γ a e p j := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (span a / γ)
  let S := (Finset.Icc (-(N:ℤ)) N).filter fun j => offset γ j ≤ span a
  have hs (j : ℤ) : j ∈ S ↔ offset γ j ≤ span a := by
    refine ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => Finset.mem_filter.mpr ⟨?_, hj⟩⟩
    have hl : (j.natAbs : ℝ) ≤ (N : ℝ) :=
      ((le_div_iff₀' h.discount).mpr hj).trans hN.le
    have ht : j.natAbs ≤ N := Nat.cast_le.mp hl
    rw [Finset.mem_Icc]
    omega
  have h0 : (0:ℤ) ∈ S := by
    rw [hs, offset, Int.natAbs_zero, Nat.cast_zero, mul_zero, span]
    linarith only [h.log_small le_rfl h.floor]
  obtain ⟨j, hj, hm⟩ := S.exists_max_image (fun k => exp (-offset γ k) * d k) ⟨0, h0⟩
  exact ⟨_, j, h, (hs j).mp hj, rfl, fun l hl =>
    (hm l ((hs l).mpr hl)).trans (le_max_right _ _)⟩

namespace Peak

variable (h : Peak d γ a e p j)
include h

theorem lower : a ≤ p := h.value.symm ▸ le_max_left _ _

theorem upper : p ≤ e := by
  rw [h.value]
  exact max_le h.floor ((mul_le_of_le_one_left (h.bound j h.mem).1
    (exp_le_one_iff.mpr (neg_nonpos.mpr (offset_nonneg h.discount.le _)))).trans
      (h.bound j h.mem).2)

theorem distance (l : ℤ) (hl : offset γ l ≤ span a) : d l ≤ exp (offset γ l) * p := by
  rw [← div_le_iff₀' (exp_pos _), div_eq_inv_mul, ← exp_neg]
  exact h.maximal l hl

private theorem good {k : ℤ} (h₁ : H ≤ e) (h₂ : p ≤ exp (-offset γ k) * H) :
    Admissible d γ a e k H := by
  have hw := h.positive.trans_le (h.lower.trans h₂)
  have hp : 0 < H := pos_of_mul_pos_right hw (exp_pos _).le
  have hf := h.lower.trans (h₂.trans (mul_le_of_le_one_left hp.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (offset_nonneg h.discount.le _)))))
  have hm := h.log_small hf h₁
  have hk : offset γ k ≤ -log a := by
    have ht := h.lower.trans (h₂.trans (mul_le_of_le_one_right (exp_pos _).le
      (h₁.trans (h.small.trans (exp_le_one_iff.mpr (by norm_num))))))
    linarith only [(log_le_iff_le_exp h.positive).mpr ht]
  refine ⟨hf, h₁, hk, ?_⟩
  intro l hl
  have hs := offset_add h.discount.le k l
  have hu : offset γ (k+l) ≤ span a := by
    unfold span
    linarith only [hk, hs, hl, Real.log_le_log h.positive hf, hm]
  have hd : d (k+l) ≤ exp (offset γ l) * H := by
    refine (h.distance _ hu).trans ((mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hs])) hp.le
  have hpow : exp (offset γ l) ^ 2 * H ≤ 1 := by
    rw [sq, ← exp_add, ← exp_log hp, ← exp_add, exp_le_one_iff]
    linarith only [hl, hm]
  apply hd.trans
  rw [← sq_le_sq₀ (mul_nonneg (exp_pos _).le hp.le) (sqrt_nonneg _), sq_sqrt hp.le, mul_pow,
    sq H, ← mul_assoc]
  exact mul_le_of_le_one_left hp.le hpow

theorem center : Admissible d γ a e 0 p :=
  h.good h.upper (by simp [offset])

theorem at_peak (hp : a < p) :
    p = exp (-offset γ j) * d j ∧ Admissible d γ a e j (d j) := by
  have he : p = exp (-offset γ j) * d j := by
    rw [h.value] at hp
    exact h.value.trans (max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le)
  exact ⟨he, h.good (h.bound j h.mem).2 he.le⟩

end Peak
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
end
