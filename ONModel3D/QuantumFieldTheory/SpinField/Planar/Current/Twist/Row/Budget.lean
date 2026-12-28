module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Cost

/-! The enlarged hit on the right-hand side of the one-box inequality
is charged to the same small hits with bounded multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics.Susceptibility.Average

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {R : Rotor V E} {x : V} {a C δ : ℝ} {L t : ℕ} {d : V → ℕ} {B S T : V → Finset V}

structure Cover (d : V → ℕ) (t L : ℕ) (B S T : V → Finset V) : Prop where
  count : ∀ y, (t:ℝ)^3 ≤ ((Finset.univ.filter fun z => y ∈ B z).card : ℝ)
  near : ∀ z y, y ∈ B z → d z ≤ d y + t ∧ d y ≤ d z + t
  inner : Close d t L S
  outer : Close d t L T
  span : ∀ z y, y ∈ S z → ∀ u, y ∈ B u → u ∈ T z

theorem Cover.large (h : Cover d t L B S T) (R : Rotor V E) (x : V)
    (ha : 0 ≤ a) (ht : a*t ≤ 1) (hs : 1 ≤ t) :
    bill d a (fun z => hit R (S z) x) ≤ cost L * bill d a (fun z => hit R (B z) x) := by
  have hp : 0 < (t:ℝ)^3 := pow_pos (Nat.cast_pos.mpr hs) _
  apply le_of_mul_le_mul_left _ hp
  have he := h.outer.bound ha ht (P := fun z => hit R (B z) x)
    (fun _ => hit_nonneg R _ _)
  rw [mul_comm (cost L), mul_assoc] at he
  refine le_trans ?_ he
  rw [bill, bill, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hit_cover R hp.le ?_ x) (weight_pos _ _).le
  intro y hy
  refine (h.count y).trans (Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_))
  exact Finset.mem_filter.mpr ⟨h.span z y hy _ (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hu).2⟩

theorem Cover.small (h : Cover d t L B S T) (ha : 0 ≤ a) (ht : a*t ≤ 1)
    (hs : 1 ≤ t) (hx : d x = 0) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hl : ∀ z, hit R (B z) x ≤ (∑ y ∈ S z, due R x C y) + δ * hit R (S z) x) :
    bill d a (fun z => hit R (B z) x) ≤
      cost L * (t:ℝ)^3 * (R.M x 1 + C * bill d a (fun y => endpoint R x y 1)) +
        δ * (cost L * bill d a (fun z => hit R (B z) x)) := by
  have hu := h.inner.bound ha ht (due_nonneg R x hC)
  rw [due_bill R x hx] at hu
  refine le_trans ?_ (add_le_add hu (mul_le_mul_of_nonneg_left (h.large R x ha ht hs) hδ))
  simp only [bill, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_left_comm δ, ← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hl z) (weight_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
