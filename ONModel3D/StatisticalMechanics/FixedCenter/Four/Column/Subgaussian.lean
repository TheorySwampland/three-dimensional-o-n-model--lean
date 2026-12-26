module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Stability
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen

/-! Two-sided local exponential bound for nonnegative source profiles.
The range needed for the column test is the inverse square root of the
transverse moment, so the local estimate suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare Set
open LayerBridge.Capacity (mean_const_mul log_partition_sub_le)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : I → ℝ} {U H X : (I → Spin N) → ℝ} {R t : ℝ}

private theorem exp_upper (hH : Continuous H) (hX : Continuous X) (t : ℝ) :
    mean H (fun σ => Real.exp (t*X σ)) ≤
      Real.exp (t*mean (fun σ => H σ + t*X σ) X) := by
  let G (σ : I → Spin N) := H σ + t*X σ
  have hG : Continuous G := hH.add (hX.const_mul t)
  have hu := log_partition_sub_le hH hG
  simp only [G, add_sub_cancel_left, mean_const_mul] at hu
  have he : mean H (fun σ => Real.exp (t*X σ)) = partition G / partition H := by
    simp only [mean, partition, G, Real.exp_add, mul_comm]
  rw [he, ← Real.log_le_iff_le_exp (div_pos (LeeYang.partition_pos hG) (LeeYang.partition_pos hH)),
    Real.log_div (LeeYang.partition_pos hG).ne' (LeeYang.partition_pos hH).ne']
  exact hu

theorem subgaussian_of_admits (hab : a ≠ b) (hc : ∀ i, 0 ≤ c i)
    (hH : Continuous H) (h : ∀ s : ℝ, Admits b (fun σ => H σ + s * projection c a σ))
    (hR : 0 < R) (hk : spread (mean H) b c ≤ 2*R^2) (ht : |t| ≤ 1/(4*R)) :
    mean H (fun σ => Real.exp (t*projection c a σ)) ≤
      Real.exp (t*mean H (projection c a) + 16*R^2*t^2) := by
  let X := projection (N := N) c a
  let Y (σ : I → Spin N) := projection c b σ ^ 2
  let G (s : ℝ) (σ : I → Spin N) := H σ + s*X σ
  let K (s : ℝ) := mean (G s) Y
  let D (s : ℝ) := covariance (G s) Y X
  let W (s : ℝ) := covariance (G s) X X
  have hx : Continuous X := continuous_projection _ _
  have hy : Continuous Y := (continuous_projection _ _).pow 2
  have hz : G 0 = H := by ext; simp only [G, zero_mul, add_zero]
  have hn (s) : 0 ≤ K s := spread_nonneg (G s) b c
  have hd (s) : HasDerivAt K (D s) s := mean_deriv hH hy hx s
  have hu (s) : D s ^ 2 ≤ 3*K s ^ 3 := cubic (h s) hab hc
  have h₀ : K 0 ≤ 2*R^2 := by rw [show K 0 = mean (G 0) Y from rfl, hz]; exact hk
  let A := 1/(4*R)
  have ha : 0 ≤ A := by unfold A; positivity
  have h₁ (s) (_ : s ∈ Icc (-A) A) :
      HasDerivWithinAt (fun z => mean (G z) X) (W s) (Icc (-A) A) s :=
    (mean_deriv hH hx hx s).hasDerivWithinAt
  have h₂ (s) (hs : s ∈ Icc (-A) A) : ‖W s‖ ≤ 16*R^2 :=
    (variance_le (h s) hab hc).trans (stability (K := K) (t := s) hR hn hd hu h₀ (abs_le.mpr hs))
  have he := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le h₁ h₂
    (show (0:ℝ) ∈ Icc (-A) A from ⟨neg_nonpos.mpr ha, ha⟩) (show t ∈ Icc (-A) A from abs_le.mp ht)
  rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at he
  refine (exp_upper hH hx t).trans (Real.exp_le_exp.mpr ?_)
  rw [add_comm, ← sub_le_iff_le_add, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by
    rw [mul_left_comm, ← sq, sq_abs])

theorem subgaussian (h : Easy hab J g U) (u v : E → I) (hc : ∀ i, 0 ≤ c i)
    (hR : 0 < R) (hk : spread (mean (Large.Plane.energy a u v J g U)) b c ≤ R^2)
    (ht : |t| ≤ 1/(4*R)) :
    let H := Large.Plane.energy a u v J g U
    mean H (fun σ => Real.exp (t*projection c a σ)) ≤
      Real.exp (t*mean H (projection c a) + 16*R^2*t^2) :=
  subgaussian_of_admits hab hc (h.continuous_energy u v) (admits_shift h u v c) hR
    (hk.trans (le_mul_of_one_le_left (sq_nonneg _) one_le_two)) ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
