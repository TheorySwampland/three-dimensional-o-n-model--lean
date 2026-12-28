module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Displacement
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell

/-! # Off-origin control on moving sites

In physical coordinates the loss in moving a pin pair by a displacement
u is at most a constant times its length divided by the square of the
separation. The constant does not depend on the block size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics

theorem point_sub (q : ℕ) (x y : Site) :
    Law.point q (x-y) = Law.point q x - Law.point q y := by
  funext j
  simp only [Law.point, Pi.sub_apply, Int.cast_sub, sub_div]

theorem norm_point {q : ℕ} (hq : 1 ≤ q) (x : Site) :
    ‖Law.point q x‖ = ‖x‖ / (q : ℝ) := by
  let b : Spacing := ⟨(q : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hq)⟩
  have he : Law.point q x = ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint b.val x := by
    funext i
    change (x i : ℝ) / q = (q : ℝ)⁻¹ * (x i : ℝ)
    exact div_eq_inv_mul _ _
  rw [he,norm_sample_site]
  exact (div_eq_inv_mul _ _).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ} {i : ℕ → Site}

theorem local_variation (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s q : ℕ, 1 ≤ s → 1 ≤ q → ∀ i j : Site, 4 ≤ ‖i‖ →
      20 * ‖Law.point q j - Law.point q i‖ ≤ ‖Law.point q i‖ →
      |(q : ℝ) * D ν s j - q * D ν s i| ≤
        C * ‖Law.point q j - Law.point q i‖ / ‖Law.point q i‖^2 := by
  obtain ⟨C,hC,h⟩ := pair_displacement hν ht
  refine ⟨C,hC,?_⟩
  intro s q hs hq i j hi hj
  obtain ⟨m,hm⟩ := Stiffness.Twist.norm_eq_natCast i
  rw [hm] at hi
  have hm4 : 4 ≤ m := by exact_mod_cast hi
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← point_sub,norm_point hq,norm_point hq,hm,← mul_div_assoc,
    div_le_div_iff_of_pos_right hq'] at hj
  have hp := h s m hs hm4 i (j-i) hm.ge hj
  rw [add_comm i,sub_add_cancel] at hp
  rw [← mul_sub, abs_mul, abs_of_pos hq', ← point_sub,norm_point hq,norm_point hq,hm]
  refine (mul_le_mul_of_nonneg_left hp hq'.le).trans_eq ?_
  have hm' : 0 < (m : ℝ) := by linarith
  field_simp

/-- A single physical tolerance works for every site in the moving
window, regardless of the rate at which it approaches the target. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) {z : Point 2}
    (hz : z ≠ 0) (hi : Tendsto (fun n => Law.point (q n) (i n)) atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ j : Site, ‖Law.point (q n) j - z‖ ≤ δ →
      |(q n : ℝ) * D ν (s n) j - q n * D ν (s n) (i n)| ≤ ε := by
  obtain ⟨C,hC,h⟩ := local_variation hν ht
  have hp := norm_pos_iff.mpr hz
  have hm : Tendsto (fun n => ‖i n‖) atTop atTop := by
    refine ((tendsto_natCast_atTop_atTop.comp hq).atTop_mul_pos hp hi.norm).congr' ?_
    filter_upwards [hq.eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, norm_point hn]
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (q n : ℝ)).ne'
  let δ := min (‖z‖ / 100) (ε * (‖z‖/2)^2 / (2*C))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [hq.eventually_ge_atTop 1, hm.eventually_ge_atTop 4,
    hi.norm.eventually_const_le (half_lt_self hp),Metric.tendsto_nhds.mp hi _ hd]
    with n hn hn' hx ha j hj
  have hw : ‖Law.point (q n) j - Law.point (q n) (i n)‖ ≤ 2 * δ := by
    rw [← dist_eq_norm] at hj ⊢
    linarith only [dist_triangle_right (Law.point (q n) j) (Law.point (q n) (i n)) z,ha,hj]
  have h₁ : δ ≤ ‖z‖ / 100 := min_le_left _ _
  have h₂ : δ * (2 * C) ≤ ε * (‖z‖/2)^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hx' : 0 < ‖Law.point (q n) (i n)‖ := (half_pos hp).trans_le hx
  refine (h _ _ (hs n) hn _ _ hn' (by linarith only [h₁,hx,hw,hp])).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hw hC.le).trans
    ((show C * (2 * δ) ≤ ε * (‖z‖/2)^2 by linarith only [h₂]).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hp).le hx 2) hε.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
