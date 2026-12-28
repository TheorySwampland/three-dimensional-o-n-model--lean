module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the cost of restoring the omitted Gaussian reports across
all levels. A level pays for the expected number of centers still
active there, including the full population at the first level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset

def allowance (α C K N : ℝ) := C^3 * (2*K)^2 * N^(-(margin α/2))

variable {ν : State} {α C N x K : ℝ} {r R J f : ℕ}

theorem Level.discounted (t : Level ν α C N (step J) r x)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hx : x ≤ f * step J)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r) :
    whiteCost ν R r N α (step J) K x ≤ allowance α C K N ∧
    N^(d α (D ν r N) - k α (Q ν r N) (D ν r N) x) *
      whiteCost ν R r N α (step J) K x ≤ allowance α C K N := by
  have hg := t.gaussian he hk hr
  have hC := t.growth.constant_pos
  have hm := s.margin_bound t.start hx
  have hs : 3 * step J + 2 * sigma α (step J) ≤ margin α / 2 := by
    have hf := t.fine
    unfold margin
    unfold epsilon at hf
    linarith only [hf,t.narrow,t.width]
  unfold allowance
  constructor
  · exact hg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      t.large.le (by linarith only [hm.1,hs])) (by positivity))
  · refine (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg t.pos.le _)).trans ?_
    rw [mul_left_comm,← Real.rpow_add t.pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      t.large.le (by linarith only [hm.2.1,hs])) (by positivity)

theorem Resolution.restore_sum (t : Resolution ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r) :
    (∑ i ∈ range f, N^(d α (D ν r N)) * survive α (step J) (Q ν r N) (D ν r N) N i *
      whiteCost ν R r N α (step J) K (i * step J)) ≤ J * allowance α C K N := by
  have hC := t.growth.constant_pos
  have hn := t.pos
  have hp : 0 ≤ allowance α C K N := by unfold allowance; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.index) hp)
  rw [show (f:ℝ) * allowance α C K N = ∑ _i ∈ range f, allowance α C K N by
    rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hx := (le_add_of_nonneg_right t.width.le).trans (s.active hi').2
  rw [survive,← Real.rpow_add hn,← sub_eq_add_neg]
  exact ((t.level s hi').discounted s hx he hk hr).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
