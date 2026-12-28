module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing an integer fraction of the width leaves a uniform positive
physical margin even after allowing one extra lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter
open scoped Topology

variable {a : ℕ → Spacing} {n : ℕ → ℕ} {m M : ℕ}

private theorem fraction {l : ℕ} (hm : 1 ≤ m) (hl : m*2 ≤ l) :
    l ≤ 4*m*(l/m/2) := by
  have ht : 0 < m*2 := by omega
  have hh : 1 ≤ l/(m*2) := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hl)
  have he := Nat.lt_mul_div_succ l ht
  rw [Nat.div_div_eq_div_mul]
  exact he.le.trans ((Nat.mul_le_mul_left (m*2)
    (show l/(m*2)+1 ≤ 2*(l/(m*2)) by omega)).trans_eq (by ring))

theorem lower (ha : Vanishing a)
    (hn : Tendsto n atTop atTop)
    (hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i) (hm : 1 ≤ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop,
      d + (a i).val ≤ (a i).val * ↑(n i/m/2) := by
  let D := (M+1)*(4*m)
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have hd : 0 < (D:ℝ)⁻¹/2 := div_pos (inv_pos.mpr hp) zero_lt_two
  refine ⟨_,hd,?_⟩
  filter_upwards [hM,hn.eventually (eventually_ge_atTop (m*2)),
    (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).eventually
      (gt_mem_nhds hd)] with i hN hl hs
  have h : Layer.radius (a i) ≤ D * (n i/m/2) := by
    rw [show D = (M+1)*(4*m) from rfl,Nat.mul_assoc]
    exact hN.trans (Nat.mul_le_mul (Nat.le_succ _) (fraction hm hl))
  have hw : (a i).val⁻¹ ≤ (D:ℝ) * ↑(n i/m/2) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h)
  have he := (inv_le_iff_one_le_mul₀ (a i).property).mp hw
  have hh : (D:ℝ)⁻¹ ≤ (a i).val * ↑(n i/m/2) :=
    (inv_le_iff_one_le_mul₀ hp).mpr (he.trans_eq (by ring))
  exact le_trans (by linarith only [hs]) hh

theorem upper (ha : Vanishing a)
    (hM : ∀ᶠ i in atTop, n i ≤ M * Layer.radius (a i)) (m : ℕ) :
    ∀ᶠ i in atTop, (a i).val * ↑(2*(n i/m)) ≤ 4*(M:ℝ) := by
  filter_upwards [hM,(show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).eventually
    (gt_mem_nhds zero_lt_one)] with i hi hs
  have hp := (a i).property
  have he : (Layer.radius (a i):ℝ) < (a i).val⁻¹ + 1 :=
    Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)
  have ht : (a i).val * (Layer.radius (a i):ℝ) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left he.le hp.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ hp.ne',mul_one]
    linarith only [show (a i).val < 1 from hs]
  have hw : ((2*(n i/m):ℕ):ℝ) ≤ 2 * ((M:ℝ) * Layer.radius (a i)) := by
    exact_mod_cast Nat.mul_le_mul_left 2 ((Nat.div_le_self (n i) m).trans hi)
  refine (mul_le_mul_of_nonneg_left hw hp.le).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
