module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sufficiently fine final level makes the total cost
of replacing the terminal arcs smaller than the required power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Real Set

variable {E D h b σ : ℝ} {B k : ℕ}

theorem choose_depth (hb : 0 < b) :
    ∃ B : ℕ, 4 < B ∧ 2 ≤ B*b := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (4:ℝ) (2/b))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hB
  exact ⟨B,by exact_mod_cast hl,((div_lt_iff₀ hb).mp hu).le⟩

theorem last_cost (hh : h ∈ Ioc (0:ℝ) 1) (hb : 0 < b)
    (hB : 2 ≤ B*b) (hs : σ ≤ 1) (he : 0 < E) (hd : 2*π*E ≤ D)
    (hk : 2*π/(2:ℝ)^k ≤ h^B) :
    2^k*(E*(2*π/(2:ℝ)^k)^(1+b)) ≤ D*h^(1+σ) := by
  have hp : 0 < 2*π/(2:ℝ)^k := by positivity
  have hi : (2*π/(2:ℝ)^k)^b ≤ h^(1+σ) := by
    refine (rpow_le_rpow hp.le hk hb.le).trans ?_
    rw [← rpow_natCast_mul hh.1.le]
    exact rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith only [hB,hs])
  have hh' := hh.1
  rw [rpow_add hp,rpow_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul hd hi (by positivity)
    ((by positivity : 0 ≤ 2*π*E).trans hd))
  field_simp

theorem first_depth (hh : h ∈ Ioc (0:ℝ) 1)
    (hk : 2*π/(2:ℝ)^k ≤ h^B) : 1 ≤ k := by
  by_contra! hn
  rw [show k = 0 by omega,pow_zero,div_one] at hk
  linarith only [hk,show h^B ≤ 1 from pow_le_one₀ hh.1.le hh.2,pi_gt_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
