module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Stair

/-! Integrating an arbitrary fixed finite update against the
independent leaf table gives a single bounded Lipschitz readout on
the vector of all leaf coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open Layer.Match
open UniqueCFT.Report (Law)

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    {T : (I → ℝ) → Law A} {C : ℝ} {r : ℕ}

abbrev Input (I : Type) (r : ℕ) := ↥(box r) × I → ℝ

def leaf (T : (I → ℝ) → Law A) (x : Input I r) (d : ↥(box r)) :=
  T (fun i => x (d,i))

def rule (T : (I → ℝ) → Law A) (K : Word A r → Law (B × Tag.Bits)) (j : Fin 2)
    (x : Input I r) := ((Law.array (leaf T x)).bind K).mean (Tag.mark j)

omit [Fintype I] in
theorem rule_bound (T : (I → ℝ) → Law A) (K : Word A r → Law (B × Tag.Bits)) (j : Fin 2)
    (x : Input I r) : |rule T K j x| ≤ 1 :=
  Law.abs_mean_bound _ fun a => (Tag.abs_mark j a).le

theorem rule_le (h : Draw.Stable T C) (K : Word A r → Law (B × Tag.Bits)) (j : Fin 2)
    (x y : Input I r) :
    |rule T K j x - rule T K j y| ≤ Fintype.card ↥(box r) * C * ‖y-x‖ := by
  rw [rule,rule,Law.bind_mean,Law.bind_mean]
  refine (Noise.mean_gap _ _ _ (C := 1) (fun a =>
    (K a).abs_mean_bound (fun b => (Tag.abs_mark j b).le))).trans ?_
  rw [one_mul]
  refine (Change.array_le _ _).trans ?_
  rw [mul_assoc,← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  refine (h.bound (fun k => x (d,k)) (fun k => y (d,k))).trans
    (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => norm_le_pi_norm (y-x) (d,k)

theorem rule_continuous (h : Draw.Stable T C) (K : Word A r → Law (B × Tag.Bits))
    (j : Fin 2) : Continuous (rule T K j) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (Fintype.card ↥(box r) * C))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) h.nonneg),Real.dist_eq,
    dist_eq_norm,norm_sub_rev]
  exact rule_le h K j x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
