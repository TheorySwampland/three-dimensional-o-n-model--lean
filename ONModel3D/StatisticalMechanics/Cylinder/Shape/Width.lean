module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Ordinary
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Result
import Mathlib.Tactic

/-! Monotonicity of the ordinary heat trace at fixed even width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem widths_le : widths ≤ atTop := inf_le_left

theorem even : ∀ᶠ L in widths, Even L.val :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem eventually_width {q : ℕ+ → Prop} :
    (∀ᶠ L in widths, q L) ↔ ∀ᶠ L : ℕ+ in atTop, Even L.val → q L :=
  eventually_inf_principal

theorem time (hL : Even L.val) (hr : 0 < r) :
    ∃ m : ℕ, 0 < m ∧ r * L.val = 2 * m := by
  obtain ⟨m,hm⟩ := hL.mul_left r
  have hp := Nat.mul_pos hr L.pos
  exact ⟨m, by omega, hm.trans (two_mul _).symm⟩

theorem theta_pos (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    0 < theta N L β r := by
  obtain ⟨m,hm,he⟩ := time hL hr
  rw [theta, he]
  exact zero_lt_one.trans_le (Stationary.one_le_theta N L hβ hm)

theorem mono (N L : ℕ+) (hβ : 0 ≤ β) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Spectral.theta N L β (Vacuum.lead N L β) n ≤ Spectral.theta N L β (Vacuum.lead N L β) m := by
  have h := Vacuum.vacuum N L β
  refine hasSum_le (fun E => ?_) (Spectral.ordinary hβ h (hm.trans hmn))
    (Spectral.ordinary hβ h hm)
  by_cases ht : Spectral.level N L β (Vacuum.lead N L β) E = ⊥
  · rw [ht, finrank_bot, Nat.cast_zero, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hmn))
    (Spectral.energy_nonneg h ht)

theorem H_double (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    H N L β (2*r) ≤ H N L β r := by
  have ht := theta_pos N hβ hL (Nat.mul_pos (by decide : 0 < 2) hr)
  obtain ⟨m,hm,he⟩ := time hL hr
  apply Real.log_le_log ht
  exact mono N L hβ (by omega) (by rw [mul_assoc]; omega)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
