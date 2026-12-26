module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Standard
import Mathlib.Tactic

/-! A one-doubling estimate with a growing geometric weight upgrades ordinary convergence to convergence at that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open scoped Topology

variable {w f : ℕ+ → ℝ} {q ε m : ℝ} {L : ℕ+}

theorem orbit_bound (hd : ∀ R : ℕ+, L ≤ R → Even R.val →
    |f (2*R) - f R| ≤ ε / w R - ε / w (2*R))
    (hL : Even L.val) (n : ℕ) :
    L ≤ 2^n * L ∧ Even ((2^n * L : ℕ+).val) ∧
      |f (2^n * L) - f L| ≤ ε / w L - ε / w (2^n * L) := by
  induction n with
  | zero => simp [hL]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine ⟨ih.1.trans (le_mul_of_one_le_left' (by decide : (1:ℕ+) ≤ 2)), ?_, ?_⟩
    · exact even_two_mul _
    refine (abs_sub_le _ (f (2^n * L)) _).trans ?_
    exact (add_le_add (hd _ ih.1 ih.2.1) ih.2.2).trans_eq (by ring)

theorem orbit_step (hw : ∀ L, 0 < w L) (h₂ : ∀ L, w (2*L) = q * w L) (hq : 1 < q)
    (hh : |w L * (f (2*L) - f L)| ≤ ε * (1 - q⁻¹)) :
    |f (2*L) - f L| ≤ ε / w L - ε / w (2*L) := by
  rw [abs_mul, abs_of_pos (hw _)] at hh
  rw [h₂]
  apply le_of_mul_le_mul_left _ (hw L)
  have := zero_lt_one.trans hq
  have := hw L
  exact hh.trans_eq (by field_simp)

theorem geometric (hw : ∀ L, 0 < w L) (h₂ : ∀ L, w (2*L) = q * w L) (hq : 1 < q)
    (hf : Tendsto f widths (𝓝 m))
    (hd : Tendsto (fun L => w L * (f (2*L) - f L)) widths (𝓝 0)) :
    Tendsto (fun L => w L * (f L - m)) widths (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := half_pos he
  have hh : 0 < ε/2 * (1 - q⁻¹) := mul_pos hp (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
  have hv := hd.abs
  rw [abs_zero] at hv
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventually_width.mp (hv.eventually_le_const hh))
  filter_upwards [even, (eventually_ge_atTop R).filter_mono widths_le] with L hL hr
  obtain ⟨P,hP⟩ := eventually_atTop.1 (eventually_width.mp
    (Metric.tendsto_nhds.mp hf _ (div_pos hp (hw L))))
  let n := P.val
  obtain ⟨-,hs,hh⟩ := orbit_bound
    (fun U hU hu => orbit_step hw h₂ hq (hR U (hr.trans hU) hu)) hL n
  have hu : P ≤ 2^n * L := by
    change P.val ≤ ((2^n * L : ℕ+).val)
    rw [PNat.mul_coe, PNat.pow_coe]
    exact (Nat.lt_two_pow_self : n < 2^n).le.trans (Nat.le_mul_of_pos_right _ L.pos)
  have hz := hP _ hu hs
  rw [Real.dist_eq] at hz
  rw [abs_sub_comm] at hh
  have hi := (abs_sub_le (f L) (f (2^n * L)) m).trans_lt
    (add_lt_add_of_le_of_lt (hh.trans (sub_le_self _ (div_pos hp (hw _)).le)) hz)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hw L)]
  rw [← add_div, add_halves] at hi
  exact (lt_div_iff₀' (hw L)).mp hi

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
