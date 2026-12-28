module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.First
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One weight for a pair of ordinary labels. Its average and its
value away from the starting point use the same density bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average
open NonGaussian.Relative.Weak (State)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {m n s l : ℕ} {D A : Finset Site} {P : Site → V}
    {C u t f U θ : ℝ} {y : Site}

def cap (C : ℝ) := 1 + C * (C + C)

theorem cap_pos (C : ℝ) (hc : 0 ≤ C) : 0 < cap C := by
  unfold cap
  positivity

def weight (R : Rotor V E) (P : Site → V) (C u : ℝ) (y z : Site) :=
  u + C * ((State.ofGraph R.base 1 P).pair y z + C * u)

theorem Chart.weight_ge (h : Chart D A P R m n s C u t) (y z : Site) :
    u ≤ weight R P C u y z := by
  have hc := zero_le_one.trans h.unit
  exact le_add_of_nonneg_right (mul_nonneg hc
    (add_nonneg ((State.ofGraph R.base 1 P).nonneg _) (mul_nonneg hc h.density.le)))

theorem Chart.weight_sum (h : Chart D A P R m n s C u t) (hy : y ∈ A) :
    (∑ z : ↥D, weight R P C u y z) ≤ D.card * (cap C * u) := by
  have hc := zero_le_one.trans h.unit
  have he := h.upper y hy
  rw [← Finset.sum_coe_sort D] at he
  simp only [weight,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hc)).trans_eq ?_
  unfold cap
  ring

theorem Chart.weight_far (h : Chart D A P R m n s C u t) (hy : y ∈ A)
    (hs : s = n + (l+1)) (z : ↥D) (hz : ((2^l:ℕ):ℝ) ≤ dist z.val y) :
    weight R P C u y z ≤ cap C * u := by
  have hc := zero_le_one.trans h.unit
  have he := h.apart l hs y hy z z.property (by simpa using hz)
  unfold weight cap
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hc)).trans_eq ?_
  ring

theorem Chart.mean (h : Chart D A P R m n s C u t) (hy : y ∈ A) :
    (D.card:ℝ)⁻¹ * (∑ z ∈ D, (State.ofGraph R.base 1 P).pair y z) ≤ C*u := by
  have hd : 0 < (D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h.nonempty
  rw [inv_mul_le_iff₀ hd,← mul_assoc,mul_comm (D.card:ℝ)]
  exact h.upper y hy

theorem Chart.path_cost (h : Chart D A P R m n s C u t) (hy : y ∈ A) (z : ↥D)
    (hU : 1 ≤ U) (ht : 0 ≤ θ) (hu : 1 ≤ θ * U) (k : ℕ) (hk : k ≤ m) :
    (∑ x : Fin k → ↥D, path R (P y) (P z) (marks P x)) ≤
      weight R P C u y z * saving θ k * (U*t)^k := by
  have hc := zero_le_one.trans h.unit
  have h₁ := h.tick.le
  have h₂ := h.density.le
  have hw := h₂.trans (h.weight_ge y z)
  have hgain : 1 ≤ saving θ k * U^k := by
    rcases k.eq_zero_or_pos with h₀|h₀
    · simp [h₀,saving]
    rw [saving,ite_eq_right h₀.ne']
    exact hu.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hU h₀.ne') ht)
  refine (h.vacuum y hy z z.property k hk).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.mean hy)) (by positivity)).trans ?_
  rw [mul_right_comm C]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₂) (pow_nonneg h₁ _)).trans ?_
  change weight R P C u y z * t^k ≤ _
  refine (le_mul_of_one_le_right (mul_nonneg hw (pow_nonneg h₁ _)) hgain).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
