module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Decay.Log
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the original test as the outer square doubles. The area
bound at a tip pays for a quarter power of the new relative height.
The residual at infinity vanishes separately for each fixed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real Filter
open scoped Topology

private theorem tip_cost {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    min ((1+u)^(1/16:ℝ)) (v^4*u^2) ≤ (1+u)^(1/5:ℝ)*v^(1/4:ℝ) := by
  have h₁ : 1 ≤ 1 + u := le_add_of_nonneg_right hu.le
  have h₂ : 1 ≤ (1+u)^(1/16:ℝ) := one_le_rpow h₁ (by norm_num)
  have hi : min ((1+u)^(1/16:ℝ)) (v^4*u^2) ≤
      (1+u)^(1/16:ℝ)*(v^4*u^2)^(1/16:ℝ) := by
    rcases le_total 1 (v^4*u^2) with h|h
    · exact (min_le_left ..).trans (le_mul_of_one_le_right (zero_le_one.trans h₂)
        (one_le_rpow h (by norm_num)))
    have hl := rpow_le_rpow_of_exponent_ge (by positivity : 0 < v^4*u^2)
      h (by norm_num : (1:ℝ)/16 ≤ 1)
    rw [rpow_one] at hl
    exact (min_le_right ..).trans (hl.trans (le_mul_of_one_le_left (by positivity) h₂))
  have he : (v^4*u^2)^(1/16:ℝ) = v^(1/4:ℝ)*u^(1/8:ℝ) := by
    rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul hv.le,
      ← rpow_natCast_mul hu.le]
    norm_num
  rw [he,mul_comm (v^(1/4:ℝ)) (u^(1/8:ℝ)),← mul_assoc] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hu.le
    (le_add_of_nonneg_left zero_le_one) (by norm_num : (0:ℝ) ≤ 1/8))
    (zero_le_one.trans h₂)).trans ?_
  rw [← rpow_add (by positivity)]
  exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)

private theorem tail_scale {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (j : ℕ) :
    (1+2^j*r)^(1/5:ℝ)*(q/2^j)^(1/4:ℝ) ≤
      (1+r)^(1/5:ℝ)*q^(1/4:ℝ)*((2:ℝ)^(1/5:ℝ)/2^(1/4:ℝ))^j := by
  have hh : 1+2^j*r ≤ 2^j*(1+r) := by
    rw [mul_add,mul_one]
    exact add_le_add_left (one_le_pow₀ (by norm_num)) _
  refine (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/5))
    (by positivity : 0 ≤ (q/2^j)^(1/4:ℝ))).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity),div_rpow hq.le (by positivity),div_pow,
    ← rpow_natCast_mul zero_le_two j (1/5),← rpow_natCast_mul zero_le_two j (1/4),
    mul_comm (j:ℝ) (1/5),mul_comm (j:ℝ) (1/4),rpow_mul_natCast zero_le_two,
    rpow_mul_natCast zero_le_two]
  ring

theorem tail_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r q : ℝ, 0 < r → 0 < q → q ≤ 1 →
      ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      (∀ j : ℕ, let u := 2^j*r; let v := q/2^j
        x j ≤ x (j+1) + 4*min (D*(1+u)^(1/16:ℝ)) (D*v^4*u^2) +
          D*v*(1+|Real.log v|)*(1+u)^(1/16:ℝ)) →
      x 0 ≤ C*(1+r)^(1/5:ℝ)*q^(1/4:ℝ) := by
  obtain ⟨L,hL,hl⟩ := log_power (show (1:ℝ)/4 < 1 by norm_num)
  let ρ := (2:ℝ)^(1/5:ℝ)/2^(1/4:ℝ)
  have hp : 0 ≤ ρ := by unfold ρ; positivity
  have ht : ρ < 1 := (div_lt_one (by positivity)).mpr
    (rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num))
  refine ⟨D*(4+L)*(1-ρ)⁻¹,by have := sub_pos.mpr ht; positivity,?_⟩
  intro r q hr hq hq' x hx h
  let A := D*(4+L)*((1+r)^(1/5:ℝ)*q^(1/4:ℝ))
  have step (j : ℕ) : x j ≤ x (j+1) + A*ρ^j := by
    let u := 2^j*r
    let v := q/2^j
    have hu : 0 < u := by unfold u; positivity
    have hv : 0 < v := by unfold v; positivity
    have hv' : v ≤ 1 := div_le_one_of_le₀
      (hq'.trans (one_le_pow₀ one_le_two)) (by positivity)
    have hh := h j
    dsimp only at hh
    rw [add_assoc, mul_assoc D,← mul_min_of_nonneg _ _ hD] at hh
    have hc := mul_le_mul_of_nonneg_left (tip_cost hu hv) hD
    have ha := mul_le_mul_of_nonneg_left (hl v hv hv') hD
    rw [← mul_assoc] at ha
    have hb := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hu.le)
      (by norm_num : (1:ℝ)/16 ≤ 1/5)
    have hd := mul_le_mul ha hb (by positivity) (by positivity)
    refine hh.trans (add_le_add le_rfl ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) hd).trans ?_
    unfold A ρ
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (tail_scale hr hq j) (show 0 ≤ D*(4+L) by positivity) |>.trans_eq
        (by ring))
  have hi (n : ℕ) : x 0 ≤ x n + ∑ j ∈ Finset.range n, A*ρ^j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,step n]
  have hb := ge_of_tendsto' (hx.add ((hasSum_geometric_of_lt_one hp ht).mul_left A).tendsto_sum_nat) hi
  rw [zero_add] at hb
  exact hb.trans_eq (by unfold A; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
