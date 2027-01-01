module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same threshold controls every clipped leg and the full word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}


variable {c α : ℝ}

theorem simultaneous (hB : 1 ≤ B) (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    (hc : 0 < c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hp : ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ exp (-(2*c)*j)^4)
    (hm : t.moment k 1 (4*k) ≤ exp (c*j)) :
    testNorm k r (evaluate t (cut t k r C₀ δ) - evaluate t (fun x i => (t.leg x i).f)) ≤
      exp (-c*j) * ((k+1:ℝ)*(2*B))^(t.legs.card+1) ∧
    ∀ i ∈ t.legs, ∑ x ∈ t.atoms, t.q x * |coeff 0 (cut t k r C₀ δ x i) -
      coeff 0 (t.leg x i).f| ≤ exp (-c*j) * B := by
  have hb := zero_le_one.trans hB
  have hj := Nat.cast_nonneg (α := ℝ) j
  constructor
  · have hm' := hm.trans (le_self_pow₀ (one_le_exp_iff.mpr (mul_nonneg hc.le hj)) (by decide : 4 ≠ 0))
    refine (trimmed t hB hs (exp_pos _).le (exp_pos _).le hr hu hp hm').trans ?_
    rw [← exp_add,show -(2*c)*j+c*j = -c*j by ring,mul_pow (k+1:ℝ) (2*B),mul_left_comm (k+1:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_left
        (Nat.cast_nonneg (α := ℝ) k)) (Nat.succ_ne_zero _)) (by positivity)) (exp_pos _).le
  intro i hi
  refine (single t hB hs hp hi).trans (mul_le_mul_of_nonneg_right ?_ hb)
  rw [← exp_natCast_mul,exp_le_exp]
  push_cast
  linarith only [mul_nonneg hc.le hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
