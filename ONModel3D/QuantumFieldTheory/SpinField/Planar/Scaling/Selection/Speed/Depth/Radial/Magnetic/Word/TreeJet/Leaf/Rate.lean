module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the moment order after the test radius and the positive cutoff, with decay fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable {α a c : ℝ}

def charge (c : ℝ) := min 1 (c/16)

theorem charge_pos (hc : 0 < c) : 0 < charge c := lt_min zero_lt_one (by positivity)

theorem rare (k : ℕ) (hc : 0 < c) (ha : 0 < α) (hd : 0 < δ) :
    ∃ l ≥ k, ∀ᶠ j : ℕ in atTop, ∀ t : WordJet.Table, t.legs.card ≤ j →
      t.moment k 1 (4*l) ≤ exp (charge c*j) →
      (∀ i ∈ t.legs, ∑ x ∈ t.atoms, t.q x * large t C₀ x i ≤ exp (-c*j)) →
      ∑ x ∈ discarded t k (Arm.test α k j) C₀ δ, t.q x ≤ exp (-(2*charge c)*j)^4 := by
  obtain ⟨p,hp⟩ := TreeJet.exponent k ha hd c
  have h := charge_pos hc
  refine ⟨max k p,le_max_left ..,?_⟩
  filter_upwards [hp,length_budget h] with j hj he t hl hm hu
  have hr : 0 ≤ Arm.test α k j := (exp_pos _).le
  have ht : Arm.test α k j ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have h₀ := Nat.cast_nonneg (α := ℝ) j
  have h₁ : charge c ≤ 1 := min_le_left ..
  have h₂ : 16 * charge c ≤ c := by linarith only [show charge c ≤ c/16 from min_le_right ..]
  have hm' : t.moment k 1 p ≤ exp j :=
    (smaller t (by omega : p ≤ 4 * max k p)).trans (hm.trans (exp_le_exp.mpr
      (mul_le_of_le_one_left h₀ h₁)))
  have hh := (mul_le_mul_of_nonneg_left hm'
    (pow_nonneg (div_nonneg hr hd.le) p)).trans hj
  have hh' : (exp (c*j)^8)⁻¹ ≤ exp (-c*j) := by
    rw [← exp_natCast_mul,← exp_neg,exp_le_exp]
    push_cast
    linarith only [mul_nonneg hc.le h₀]
  refine (mass_bound t hr ht hd hu p).trans ((add_le_add le_rfl (hh.trans hh')).trans ?_)
  rw [← add_one_mul]
  have hl' : (t.legs.card:ℝ) ≤ j := by exact_mod_cast hl
  refine (mul_le_mul_of_nonneg_right ((add_le_add hl' le_rfl).trans he) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_natCast_mul,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₂ h₀,mul_nonneg h.le h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
