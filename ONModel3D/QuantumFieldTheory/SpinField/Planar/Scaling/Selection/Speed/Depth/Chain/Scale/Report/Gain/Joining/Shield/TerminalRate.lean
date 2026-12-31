module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform terminal shielding follows from the large-radius screen.
The constants are chosen before the block law and the transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {d D : ℝ} {m n N : ℕ} {X A : Type} [Fintype X] [Fintype A]
    {p : Law (Word X N)} {b : X → A} {E : ℝ}

omit [Fintype A] in
theorem trivial_terminal (h : box n ⊆ box N) (he : 1 ≤ E) : Carrier.Balance.Shield p b m h E := by
  intro F hf _
  refine ⟨fun _ => 0,fun H hh _ => ?_⟩
  change |∑ x, p.mass x * ((F x - 0) * H x)| ≤ E
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans (sum_le_sum (g := p.mass) ?_) (p.total.trans_le he))
  intro x _
  rw [sub_zero,abs_mul,abs_of_pos (p.positive x),abs_mul]
  exact mul_le_of_le_one_right (p.positive _).le
    ((mul_le_of_le_one_right (abs_nonneg _) (hh x)).trans (hf x))

theorem terminal_rate (hd : 0 < d) (hD : 0 < D) (n₀ : ℕ) :
    ∃ C > (0:ℝ), ∀ {X A : Type} [Fintype X] {m n N : ℕ}
    {p : Law (Word X N)} {b : X → A} (h : box n ⊆ box N), 2*m+32 ≤ n →
    (n₀ ≤ n-4 → Joining.Deep p.mass (coarse b) 0 m (n-4)
      (D*(1+((n-4:ℕ):ℝ))^3*exp (-(d*((n-4:ℕ):ℝ))))) →
    Carrier.Balance.Shield p b m h (C*exp (-(d/4*n))) := by
  obtain ⟨B,hB,hb⟩ := Carrier.power_decay 3 hd
  let C := max (D*B) (exp (d/4*((n₀+4:ℕ):ℝ)))
  refine ⟨C,lt_of_lt_of_le (mul_pos hD hB) (le_max_left _ _),?_⟩
  intro X A _ m n N p b h hm hs
  by_cases hn : n₀ ≤ n-4
  · have hl : (n:ℝ) ≤ 2*((n-4:ℕ):ℝ) := by
      exact_mod_cast (show n ≤ 2*(n-4) by omega)
    have h₀ := terminal h (hs hn)
    intro F hf hr
    obtain ⟨g,hg⟩ := h₀ F hf hr
    refine ⟨g,fun H hh he => (hg H hh he).trans ?_⟩
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hb _ (Nat.cast_nonneg _)) hD.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl hd.le]))
      (Real.exp_pos _).le ((mul_pos hD hB).le.trans (le_max_left _ _))
  apply trivial_terminal h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  have hl : (n:ℝ) ≤ ((n₀+4:ℕ):ℝ) := by exact_mod_cast (show n ≤ n₀+4 by omega)
  exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hl hd.le])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
