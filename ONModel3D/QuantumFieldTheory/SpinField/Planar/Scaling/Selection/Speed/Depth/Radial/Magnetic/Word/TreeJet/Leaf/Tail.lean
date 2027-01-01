module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the total seminorm on an exceptional set using one fourth power of its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}


theorem tail (hB : 1 ≤ B) (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    {s : Finset t.Ω} (h : s ⊆ t.atoms) (he : 0 ≤ e) (hw : 0 ≤ W)
    (hp : ∑ x ∈ s, t.q x ≤ e^4) (hm : t.moment k 1 (4*k) ≤ W^4) :
    ∑ x ∈ s, t.q x * testNorm k 1 (∏ i ∈ t.legs.insertNone, t.source x i) ≤
      (k+1:ℝ) * (e * W * (2*B)^(t.legs.card+1)) := by
  have hb : 0 ≤ 2*B := by linarith
  have ha := fourth_tail (A := t.size k 1) (pow_nonneg hb _) he hw h t.q_nonneg hp
    ((t.subword hB hs).padded hB t.q_nonneg) hm
  rw [← card_insertNone]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := h hx
  rw [mul_left_comm (k+1:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (t.q_nonneg _ hx')
  have hu := t.one_le_size k 1 x
  have hn : 0 ≤ ∏ i ∈ t.legs.insertNone, (t.baseline x i + 1) :=
    prod_nonneg fun i _ => add_nonneg ((apply_nonneg _ _).trans (t.baseline_eq x hx' i).le) zero_le_one
  rw [testNorm,radius_eq]
  calc
    _ ≤ ∑ _ ∈ range (k+1), t.size k 1 x ^ k *
        ∏ i ∈ t.legs.insertNone, (t.baseline x i + 1) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_one,one_pow,mul_one]
      have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
      exact (coeff_product (N := realNorm) (by simp) _ _ (t.baseline x) hu
        (fun i _ => (t.baseline_eq x hx' i).le) (t.positive le_rfl k x) hd').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hd') hn)
    _ = _ := by simp [nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
