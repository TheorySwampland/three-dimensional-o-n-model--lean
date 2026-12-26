module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Moment

/-! The two cross-term estimates in center/sequence.md (5) and (6).
The weighted second moments on either tail cost U squared divided
by the square of the splitting threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

open Sweep (avg_add avg_mono avg_const_mul avg_const)

variable {M U z : ℝ} {F w : Table T R N}

namespace Moments

variable (m : Moments hab H P j c M U)
include m

theorem cross_le {Y : Table T R N} (hY : Signal hab H P j Y) (hy : Limit hab H P j U Y)
    (hz : 0 < z) (q : ℝ) (hF : Signal hab H P j F)
    (h : ∀ x ω σ, X hab H P j x ω σ * Z hab H P j c x ω σ ≤ q * F x ω σ +
      if z ≤ Y x ω σ then dev hab H P j M x ω σ ^ 2 + Z hab H P j c x ω σ ^ 2 else 0) :
    avg H P (cross hab H P j c) ≤
      q * avg H P (fun x ω σ => entrance hab H P j x ω σ * F x ω σ) + 2 * (U^2/z^2) := by
  have he := entry_weight hab m.cont P j
  have hw := tail_weight m.cont hY z
  have hd := signal_dev hab m.cont P j M
  have hg := signal_Z hab m.cont P j c
  let w := tail hab H P j Y z
  let f := fun x ω σ => entrance hab H P j x ω σ * F x ω σ
  let g := fun x ω σ => w x ω σ * dev hab H P j M x ω σ ^ 2
  let k := fun x ω σ => w x ω σ * Z hab H P j c x ω σ ^ 2
  have tf (x ω) : Tame (f x ω) := tame_mul (weight_tame he x ω) (hF.tame x ω)
  have tg (x ω) : Tame (g x ω) := tame_mul (weight_tame hw x ω) (hd.tame x ω).sq
  have tk (x ω) : Tame (k x ω) := tame_mul (weight_tame hw x ω) (hg.tame x ω).sq
  have tc (x ω) : Tame (cross hab H P j c x ω) := tame_mul (weight_tame he x ω)
    (tame_mul ((signal_X hab m.cont P j).tame x ω) (hg.tame x ω))
  have ht : avg H P (cross hab H P j c) ≤ q * avg H P f + (avg H P g + avg H P k) := by
    rw [← avg_add P m.cont tg tk, ← avg_const_mul H P q f,
      ← avg_add P m.cont (fun x ω => (tf x ω).const_mul q) (fun x ω => (tg x ω).add (tk x ω))]
    apply avg_mono m.cont m.valid tc
      (fun x ω => ((tf x ω).const_mul q).add ((tg x ω).add (tk x ω)))
    intro x ω σ
    unfold cross
    refine (mul_le_mul_of_nonneg_left (h x ω σ) (he.nonneg _ _ _)).trans_eq ?_
    simp only [g, k, w, f, tail]
    split <;> ring
  have hs := mul_le_mul_of_nonneg_left (m.tail_root hY hy hz) m.nonneg
  rw [← mul_div_assoc, ← sq] at hs
  have hg' : avg H P g ≤ U^2/z^2 := (m.first w hw (tail_le m.cont _ _)).trans hs
  have hk' : avg H P k ≤ U^2/z^2 := (m.second w hw (tail_le m.cont _ _)).trans hs
  refine ht.trans (add_le_add le_rfl ?_)
  exact (add_le_add hg' hk').trans_eq (two_mul _).symm

theorem normal (hM : 0 ≤ M) (hz : 0 < z) :
    avg H P (cross hab H P j c) ≤ (M + z) * U + 2 * (U^2/z^2) := by
  refine (m.cross_le (signal_dev hab m.cont P j M) m.first hz (M + z)
    (signal_Z hab m.cont P j c) ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left m.mean (add_nonneg hM hz.le)) le_rfl)
  intro x ω σ
  have hg := (m.point x ω σ).2.2.2
  unfold dev
  split
  · rw [sq_abs]
    nlinarith only [mul_nonneg hz.le hg, sq_nonneg (X hab H P j x ω σ - M -
      Z hab H P j c x ω σ), sq_nonneg (X hab H P j x ω σ - M), sq_nonneg (Z hab H P j c x ω σ)]
  · rename_i hd
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_lt.mp (lt_of_not_ge hd)).2]) hg

theorem tower (hM : M ≤ z) (hz : 0 < z) :
    avg H P (cross hab H P j c) ≤
      z * avg H P (fun x ω σ => entrance hab H P j x ω σ * X hab H P j x ω σ) +
      2 * (U^2/z^2) := by
  apply m.cross_le (signal_Z hab m.cont P j c) m.second hz z (signal_X hab m.cont P j)
  intro x ω σ
  unfold dev
  split
  · rename_i hg
    rw [sq_abs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hg),
      sq_nonneg (X hab H P j x ω σ - M - (Z hab H P j c x ω σ - z)),
      sq_nonneg (X hab H P j x ω σ - M), sq_nonneg (Z hab H P j c x ω σ), sq_nonneg z]
  · rename_i hg
    rw [add_zero, mul_comm z]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hg) (m.point x ω σ).1

end Moments

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
