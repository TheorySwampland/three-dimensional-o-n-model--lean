module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The shell is sampled in a small cube offset by one radius.
Its shape cancels the Euclidean two-point kernel exactly, while its
support and width are controlled in the ambient supremum norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Critical.Interaction QFTInfra.Foundation

variable {Δ C r : ℝ}

theorem Profile.mono {D : Zone} {C' : ℝ} (h : Profile Δ C r D) (hc : C ≤ C') :
    Profile Δ C' r D where
  pos := h.pos
  width := h.width
  shape y hy := (h.shape y hy).imp_right (fun h₀ => h₀.trans hc)
  size := h.size.trans (mul_le_mul_of_nonneg_right hc (factor_pos Δ h.pos).le)

theorem window_profile {δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hc : factor Δ r ≤ C)
    (hs : factor Δ δ ≤ C * factor Δ r) (x : Point 2) :
    Profile Δ C r (window x δ) where
  pos := hr
  width := hδ
  shape _ _ := ⟨zero_le_one, (one_mul _).le.trans hc⟩
  size := hs

theorem radius_le_two_norm (x : Point 2) : radius x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ ≤ (2 * ‖x‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg ‖x‖]

variable {x e y : Point 2}

theorem shell_dist (he : ‖e‖ = 1) (hr : 0 < r) (hy : y ∈ (shell Δ x e r).region) :
    7*r/8 ≤ dist x y ∧ dist x y ≤ 9*r/8 := by
  change dist y (x + r • e) ≤ 2 * (r / 16) at hy
  have hd : dist x (x + r • e) = r := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  constructor
  · linarith only [hd, hy, dist_triangle x y (x + r • e)]
  · linarith only [hd, hy, dist_triangle_right x y (x + r • e)]

theorem shell_radius (he : ‖e‖ = 1) (hr : 0 < r) (hy : y ∈ (shell Δ x e r).region) :
    7*r/8 ≤ radius (x - y) ∧ radius (x - y) ≤ 9*r/4 := by
  have hd := shell_dist he hr hy
  rw [dist_eq_norm] at hd
  exact ⟨hd.1.trans (norm_le_radius _), by linarith only [hd.2, radius_le_two_norm (x-y)]⟩

theorem shell_shape_mul (he : ‖e‖ = 1) (hr : 0 < r) (hy : y ∈ (shell Δ x e r).region) :
    (shell Δ x e r).shape y * powerKernel Δ x y = 1 := by
  have hp := lt_of_lt_of_le (by positivity) (shell_radius he hr hy).1
  exact inv_mul_cancel₀ (factor_pos Δ hp).ne'

private theorem sixteenth (hu : Δ ≤ 3/4) (hr : 0 < r) :
    factor Δ (r/16) ≤ 256 * factor Δ r := by
  have h : (16 : ℝ) ^ (2 * Δ) ≤ 256 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
      (show 2 * Δ ≤ 2 by linarith only [hu])).trans (by norm_num)
  rw [factor, Real.div_rpow hr.le (by norm_num), neg_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16), div_inv_eq_mul, factor, neg_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hr _).le

theorem shell_profile (h : 1/2 < Δ) (hu : Δ ≤ 3/4) (hC : 256 ≤ C) (x : Point 2)
    {e : Point 2} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) : Profile Δ C r (shell Δ x e r) := by
  apply Profile.mono _ hC
  refine ⟨hr, div_pos hr (by norm_num), ?_, sixteenth hu hr⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := shell_radius he hr hy
  have hp : 0 < radius (x - y) := lt_of_lt_of_le (by positivity) h₁
  have hk := factor_pos Δ hp
  change 0 ≤ (factor Δ (radius (x-y)))⁻¹ ∧
    (factor Δ (radius (x-y)))⁻¹ * factor Δ r ≤ 256
  refine ⟨(inv_pos.mpr hk).le, ?_⟩
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hk]
  exact (factor_antitone (by linarith only [h] : 0 < Δ)
    (div_pos hp (by norm_num : (0 : ℝ) < 16)) (by linarith only [h₂, hr])).trans (sixteenth hu hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
