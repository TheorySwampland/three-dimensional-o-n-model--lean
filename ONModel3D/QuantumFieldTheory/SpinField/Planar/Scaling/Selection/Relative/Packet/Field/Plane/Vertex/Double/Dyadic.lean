module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Starting at the smallest hole aperture, double it until the
terminal aperture is within a factor two of the upper limit.
The incremental costs are bounded by a geometric sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical

private def rung (r : Spacing) (n : ℕ) : Spacing :=
  ⟨2^n*r.val,mul_pos (by positivity) r.property⟩

private theorem rung_succ (r : Spacing) (n : ℕ) : rung r (n+1) =
    ⟨2*(rung r n).val,mul_pos two_pos (rung r n).property⟩ := by
  apply Subtype.ext
  change 2^(n+1)*r.val = 2*(2^n*r.val)
  rw [pow_succ]
  ring

private theorem rung_zero (r : Spacing) : rung r 0 = r := Subtype.ext (by simp [rung])

theorem dyadic_telescoping (F : Spacing → ℝ) {r b : Spacing} {γ C E : ℝ}
    (hr : r.val ≤ b.val) (hγ : γ < 0) (hC : 0 ≤ C)
    (hstep : ∀ s : Spacing, r.val ≤ s.val → 2*s.val ≤ b.val → |F ⟨2*s.val,mul_pos two_pos s.property⟩-F s| ≤ C*s.val^γ)
    (hcap : ∀ s : Spacing, r.val ≤ s.val → b.val/2 ≤ s.val → s.val ≤ b.val → |F s| ≤ E) :
    |F r| ≤ E + C*r.val^γ*(1-(2:ℝ)^γ)⁻¹ := by
  classical
  have hP : ∃ n : ℕ, b.val < (rung r (n+1)).val := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b.val/r.val) (by norm_num : (1:ℝ) < 2)
    have h' := (div_lt_iff₀ r.property).mp (hn.trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
    exact ⟨n,h'⟩
  let n := Nat.find hP
  let R := rung r n
  have hlast : b.val/2 ≤ R.val := by
    have hb : b.val < (rung r (n+1)).val := Nat.find_spec hP
    rw [rung_succ] at hb
    change b.val < 2*R.val at hb
    linarith only [hb]
  have hR : R.val ≤ b.val := by
    cases hn : n with
    | zero => simpa only [R,hn,rung_zero] using hr
    | succ k =>
      have hlt : k < Nat.find hP := by change k < n; rw [hn]; omega
      exact le_of_not_gt (by simpa only [R,hn] using Nat.find_min hP hlt)
  have hbase (k : ℕ) : r.val ≤ (rung r k).val := by
    change r.val ≤ (2:ℝ)^k*r.val
    exact le_mul_of_one_le_left r.property.le (one_le_pow₀ (by norm_num))
  have hinc (k : ℕ) (hk : k+1 ≤ n) :
      |F (rung r (k+1))-F (rung r k)| ≤ C*r.val^γ*((2:ℝ)^γ)^k := by
    have hs : 2*(rung r k).val ≤ b.val := by
      have hvalue : (rung r (k+1)).val = 2*(rung r k).val :=
        congrArg Subtype.val (rung_succ r k)
      rw [← hvalue]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) r.property.le).trans hR
    rw [rung_succ]
    refine (hstep _ (hbase k) hs).trans_eq ?_
    change C*((2:ℝ)^k*r.val)^γ = _
    rw [Real.mul_rpow (by positivity) r.property.le,← Real.rpow_natCast_mul (by norm_num),
      mul_comm (k:ℝ) γ,Real.rpow_mul (by norm_num),Real.rpow_natCast]
    ring
  have hsum (k : ℕ) (hk : k ≤ n) :
      |F (rung r k)-F r| ≤ (C*r.val^γ)*∑ j ∈ Finset.range k, ((2:ℝ)^γ)^j := by
    induction k with
    | zero => simp [rung_zero]
    | succ k ih =>
      have ht : F (rung r (k+1))-F r =
          (F (rung r (k+1))-F (rung r k))+(F (rung r k)-F r) := by ring
      rw [ht,Finset.sum_range_succ,mul_add]
      exact (abs_add_le ..).trans
        ((add_le_add (hinc k hk) (ih (Nat.le_of_succ_le hk))).trans_eq (add_comm ..))
  have hq₀ := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) γ
  have hq : (2:ℝ)^γ < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγ
  have htotal := (summable_geometric_of_lt_one hq₀ hq).sum_le_tsum (Finset.range n)
    (fun j _ => pow_nonneg hq₀ j)
  rw [tsum_geometric_of_lt_one hq₀ hq] at htotal
  calc
    |F r| = |F R+(F r-F R)| := by rw [show F R+(F r-F R) = F r by ring]
    _ ≤ |F R|+|F r-F R| := abs_add_le ..
    _ ≤ E + (C*r.val^γ)*∑ j ∈ Finset.range n, ((2:ℝ)^γ)^j := by
      rw [abs_sub_comm (F r)]
      exact add_le_add (hcap R (hbase n) hlast hR) (hsum n le_rfl)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal (mul_nonneg hC (Real.rpow_nonneg r.property.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
