module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration.Site

/-! Sum a zero-mass interaction over each parallel plane. A sixth-order pointwise bound leaves fourth-order decay of the layer masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

def cross (f : Site → ℝ) (m : ℤ) := ∑' y : Fin 2 → ℤ, f (site m y)

private theorem sliced {f : Site → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C / (1+‖i‖)^6) (m : ℤ) (y : Fin 2 → ℤ) :
    |f (site m y)| ≤ (C * 2^6) * ((1+‖m‖)+‖y‖)^(-(6:ℝ)) := by
  have hm : (1+‖m‖)+‖y‖ ≤ 2 * (1 + ‖site m y‖) := by
    rw [site_norm]
    linarith only [le_max_left ‖m‖ ‖y‖,le_max_right ‖m‖ ‖y‖]
  refine (h _).trans ?_
  rw [Real.rpow_neg (by positivity),show (6:ℝ) = ↑(6:ℕ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 6) hc
  rwa [mul_pow,← mul_assoc] at hh

theorem transfer {f : Site → ℝ} (hz : HasSum f 0) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C / (1+‖i‖)^6) :
    HasSum (cross f) 0 ∧ Summable (fun m : ℤ => (m:ℝ)^2 * |cross f m|) ∧
      ∀ m : ℤ, Summable fun y => f (site m y) := by
  have he : HasSum (fun v : ℤ × (Fin 2 → ℤ) => f (site v.1 v.2)) 0 :=
    siteEquiv.hasSum_iff.mpr hz
  have hf (m : ℤ) : Summable fun y => f (site m y) := he.summable.prod_factor m
  refine ⟨he.prod_fiberwise (fun m => (hf m).hasSum),?_,hf⟩
  obtain ⟨B,hB,hb⟩ := plane_sum (p := 6) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (moment_sum.mul_left (C * 2^6 * B))
  intro m
  rw [mul_left_comm (C * 2^6 * B)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  obtain ⟨hs,ht⟩ := hb (1+‖m‖) (le_add_of_nonneg_right (norm_nonneg _))
  unfold cross
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hf m).norm).trans ?_
  refine ((hf m).norm.tsum_le_tsum (fun y => (Real.norm_eq_abs _).trans_le
    (sliced hc h m y)) (hs.mul_left (C * 2^6))).trans ?_
  rw [tsum_mul_left,mul_assoc (C * 2^6) B,show -(4:ℝ) = 2-6 by norm_num]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
