module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Point
public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Scale
import Mathlib.Tactic

/-! A random separating cut with small total square-root loss, uniformly
over monotone functionals and the three permitted aspect ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}
open Filter

theorem fixed (ha : 0 < a) (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L)
    (hr : 1 ≤ r) (hs : r ^ 2 ≤ a*L.val/8)
    (ht : 32 * (L.val : ℝ)^3 ≤ Real.exp (r/2)) (hk : constant ≤ a^2 * r^31)
    (hAB : apart (a*L.val) A B) (hW : Monotone W)
    (hX : 0 ≤ X) (hWX : ∀ S, 0 ≤ W S ∧ W S ≤ X) :
    ∃ S : Finset (Torus L b d), apart (a*L.val/8) A S ∧ apart (a*L.val/8) B Sᶜ ∧
      bill W r S ≤ r^20 * Real.sqrt (L.val * X) := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have har := mul_pos ha hL
  rcases hX.eq_or_lt with hX | hX
  · have hzero (S) : W S = 0 := le_antisymm ((hWX S).2.trans_eq hX.symm) (hWX S).1
    have hz : a * L.val / 2 ∈ Set.Ioc (a * L.val / 4) (a * L.val / 2) :=
      ⟨by linarith only [har], le_rfl⟩
    have hp := apart_cut (ξ := 0) hAB hz hs fun i => by simp [sq_nonneg r]
    exact ⟨_, hp.1, hp.2, by simp [bill, hzero, ← hX]⟩
  · have hcard := card_torus hb hd
    have ht' : 8 * (Fintype.card (Torus L b d) : ℝ) ≤ Real.exp (r / 2) := by
      linarith only [hcard, ht]
    obtain ⟨z, hz, ξ, hξ, hc, hj⟩ := select_point A hW hX hWX hr har ht'
    have hp := apart_cut hAB hz hs hξ
    refine ⟨_, hp.1, hp.2, bound ha hL (zero_lt_one.trans_le hr) hX.le
      (Finset.sum_nonneg fun j _ => jump_nonneg hW (zero_le_one.trans hr) j)
      (bill_sq hW hr hξ) ?_ hj hk⟩
    exact hc.trans ((mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 24*r^2)).trans_eq (by ring))

theorem cuts : Displacement.Cuts := by
  intro a ha α hα hα'
  have ht : Tendsto (fun L : ℕ+ => (L.val:ℝ)) Shape.widths atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).mono_left inf_le_left
  filter_upwards [ht.eventually (scale ha hα hα')] with L hL b d hb hd A B hAB W hW X hX hWX
  obtain ⟨hr, hs, he, hk⟩ := hL
  exact fixed ha hb hd hr hs he hk hAB hW hX hWX

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
