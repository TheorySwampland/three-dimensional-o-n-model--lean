module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Parameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer gaps and integer strips

A gap of order `r / N` leaves a fixed geometric margin after all
`N` shrinkings. Rounding the strip width upward preserves the face
estimate, and rounding the gap downward costs at most a factor two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β D κ x : ℝ} {J N r : ℕ}

private theorem choose_gap (hN : 1 ≤ N) (hNr : 8 * N ≤ r) :
    ∃ g : ℕ, 0 < g ∧ 8 * g ≤ r ∧ 2 * (N * g) ≤ r ∧ (r : ℝ) / g ≤ 16 * N := by
  let g := r / (8 * N)
  have hd : 0 < 8 * N := by positivity
  have hg : 0 < g := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hNr)
  have hlo : 8 * N * g ≤ r := Nat.mul_div_le _ _
  have hhi : r < 8 * N * (g + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have he : g + 1 ≤ 2 * g := by omega
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right g (Nat.le_mul_of_pos_right 8 hN)).trans hlo
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right g (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))).trans hlo
  · have h : r ≤ 16 * N * g :=
      hhi.le.trans ((Nat.mul_le_mul_left _ he).trans_eq (by ring))
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h

private theorem choose_width (hx : Large β D κ J x) (hD : 1 ≤ D)
    (hr : x ^ 4 ≤ (r : ℝ)) :
    ∃ m : ℕ, J ≤ m ∧ 0 < m ∧ D * (r : ℝ) ≤ m * x ∧ (m : ℝ) * x ≤ 2 * D * r := by
  let y := D * r / x
  have hx' : 0 < x := by linarith only [hx.two]
  have hy : x ≤ y := by
    rw [show y = D * r / x from rfl, le_div_iff₀ hx', ← sq]
    have hh : x ^ 2 ≤ x ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hx.two]) (by decide)
    exact hh.trans (hr.trans (le_mul_of_one_le_left (Nat.cast_nonneg r) hD))
  have hm : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨⌈y⌉₊, ?_, Nat.ceil_pos.mpr (hx'.trans_le hy), (div_le_iff₀ hx').mp hm, ?_⟩
  · exact_mod_cast hx.width.trans (hy.trans hm)
  · rw [← le_div_iff₀ hx', mul_assoc, mul_div_assoc]
    have hh := Nat.ceil_lt_add_one (hx'.le.trans hy)
    change (⌈y⌉₊ : ℝ) ≤ 2 * y
    linarith only [hh, hx.two, hy]

theorem choose_boxes (hx : Large β D κ J x) (hD : 1 ≤ D)
    (hr : x ^ 4 ≤ (r : ℝ)) (hN : 1 ≤ N) (hNr : 8 * N ≤ r)
    (hsep : 32 * D * J * N ≤ x) :
    ∃ g m : ℕ, 0 < g ∧ 8 * g ≤ r ∧ 2 * (N * g) ≤ r ∧
      J ≤ m ∧ J * m ≤ g ∧ 0 < m ∧ D * (r : ℝ) ≤ m * x ∧
      (r : ℝ) / g ≤ 16 * N ∧ (m : ℝ) / g ≤ 32 * D * N / x := by
  obtain ⟨g, hg, hgr, hfit, hratio⟩ := choose_gap hN hNr
  obtain ⟨m, hm, hm', hm₁, hm₂⟩ := choose_width hx hD hr
  have hx' : 0 < x := by linarith only [hx.two]
  have hD' := zero_lt_one.trans_le hD
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hmg : (m : ℝ) / g ≤ 32 * D * N / x := by
    rw [div_le_div_iff₀ hg' hx']
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hg').mp hratio) hD'.le
    linarith only [h, hm₂]
  refine ⟨g, m, hg, hgr, hfit, hm, ?_, hm', hm₁, hratio, hmg⟩
  have hu := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hg' hx').mp hmg) (Nat.cast_nonneg J)
  have hv : (J : ℝ) * m ≤ g := by
    apply le_of_mul_le_mul_right _ hx'
    linarith only [hu, mul_le_mul_of_nonneg_right hsep hg'.le]
  exact_mod_cast hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
