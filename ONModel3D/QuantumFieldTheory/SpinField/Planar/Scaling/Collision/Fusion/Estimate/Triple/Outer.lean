module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! Outer distances in the two-scale exchange. The same constant is
valid for every pair of dyadic record radii, including the case of one
leg of arbitrary length above its auxiliary cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open Filter NonGaussian
open NonGaussian.Threshold (axial boxSum_pos twoPoint_nonneg)
open Critical (slidingConstant pointDecayConstant)

variable {ν : State} {i j : ℕ} {C : ℝ}

/-- A regular box controls every displacement in a fixed multiple of it. -/
theorem magnetic_lower_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C)
    (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, Charge.Regular (boxSum ν) (3-ρ.val) C (2^j) →
      ∀ x ∈ box (L * 2^j), A ν (2^j) ≤ K * twoPoint ν x := by
  obtain ⟨K,hK,h⟩ := Qualification.axial_of_decay hν (p := 3-ρ.val)
    (by linarith only [ρ.property.2]) (by linarith only [ρ.property.1]) (Real.logb 2 C) (3*L)
  refine ⟨K,hK,fun j hj x hx => ?_⟩
  have hg := h j (fun k hk => by
    have hr : Charge.Regular (boxSum ν) (-(-(3-ρ.val))) C (2^j) := by rwa [neg_neg]
    simpa only [neg_mul,sub_eq_add_neg] using
      Long.Range.regular_log (boxSum_pos hν) (zero_lt_one.trans_le hC) hr hk)
  have ha : axial ν (3*L*2^j) ≤ twoPoint ν x :=
    Charge.twoPoint_axis_le hν (by rw [Nat.mul_assoc]; exact Charge.Cube.l1_le hx)
  rw [A, Nat.cast_pow, Nat.cast_two, div_le_iff₀ (by positivity), mul_right_comm]
  exact hg.trans (mul_le_mul_of_nonneg_left ha (by positivity))

private theorem remote_far {y : Site} (hy : Remote j y) :
    Dipole.Label.Far (2^j) (far (2^j)) y := by
  unfold Dipole.Label.Far
  rw [Nat.cast_pow,Nat.cast_two]
  linarith only [hy.1, show 0 < (2:ℝ)^j by positivity]

private theorem remote_norm {y : Site} (hy : Remote j y) :
    (↑(2^j:ℕ) : ℝ) ≤ ‖y-far (2^j)‖ := by
  rw [← dist_eq_norm,dist_comm]
  exact remote_far hy

/-- Bounds for the ordinary and charge-two costs of the far mark.
The one-leg estimate uses the actual cutoff k of the other leg. -/
theorem outer_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i : ℕ in atTop,
      ∀ j : ℕ, i+2 ≤ j → GoodAt ρ ν C i j → OuterAt ρ ν j K := by
  obtain ⟨D,hD,hd⟩ := magnetic_lower_at ρ hν hC 8
  obtain ⟨Z,hZ,h⟩ := NearLeg.control hν (ρ := ρ.val)
    (zero_le_one.trans ρ.property.1.le) (ρ.property.2.trans (by norm_num))
  obtain ⟨K,hK,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop pointDecayConstant).and
      ((eventually_ge_atTop (Z * slidingConstant * C)).and
        (eventually_ge_atTop (Z * slidingConstant)))))).exists
  refine ⟨K,hK,Eventually.of_forall fun i j _ hj => ?_⟩
  have hr : 0 < (2:ℕ)^j := by positivity
  have ha := (A_pos hν hr).le
  have hb := (Qualification.amplitude_pos hν (2^j)).le
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy
    have hx : far (2^j) - y ∈ box (8*2^j) := by
      rw [Critical.mem_box_norm,← dist_eq_norm]
      simpa using hy.2
    rw [div_le_iff₀' (zero_lt_one.trans_le hK)]
    exact (hd j hj.outer _ hx).trans
      (mul_le_mul_of_nonneg_right h₁ (twoPoint_nonneg hν _))
  · intro y hy
    have hp := (NearLeg.Mirror.magnetic hν (remote_far hy)).trans (Threshold.axial_upper hν hr)
    rw [mul_div_assoc] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right h₂ ha)
  · intro y hy
    rw [B,Qualification.amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _)]
    exact (NearLeg.Mirror.charge hν (remote_far hy)).trans
      (le_mul_of_one_le_left (Charge.axial_nonneg hν _) hK)
  · intro y z hy hz
    rw [H,NearLeg.Mirror.center hν]
    exact (Long.Outward.regular_pair hν hZ h hj.charge (remote_norm hy) (remote_norm hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ ha) hb)
  · intro y hy k hk p hp
    rw [H,Bridge.fourPoint_comm_right,NearLeg.Mirror.center hν]
    have hn : (↑(2^j:ℕ):ℝ) ≤ ‖far (2^j)-y‖ := by
      rw [norm_sub_rev]
      exact remote_norm hy
    have hw : (2:ℝ)^k ≤ ‖far (2^j)-y‖ :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by simpa using hn)
    rw [dist_eq_norm] at hp
    refine (h k _ _ hp hw).trans (mul_le_mul_of_nonneg_right ?_ (NearLeg.width_pos hν _ _).le)
    refine (mul_le_mul_of_nonneg_left (Long.Outward.outer_density hν hr hn)
      (zero_le_one.trans hZ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₄ ha

theorem magnetic_lower (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, Charge.Regular (boxSum ν) (5/4) C (2^j) →
      ∀ x ∈ box (L * 2^j), A ν (2^j) ≤ K * twoPoint ν x := by
  have h := magnetic_lower_at Slope.base hν hC L
  rwa [show 3 - Slope.base.val = 5/4 by norm_num [Slope.base]] at h

theorem outer (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i : ℕ in atTop,
      ∀ j : ℕ, i+2 ≤ j → Good ν C i j → Outer ν j K := by
  obtain ⟨K,hK,h⟩ := outer_at Slope.base hν C hC
  exact ⟨K,hK,h.mono fun _ hi j hij hg => (hi j hij hg.at_base).original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
