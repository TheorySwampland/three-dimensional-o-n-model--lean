module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition

/-! The reference contact region can shrink at any fixed smoothing
power while containing arbitrarily many lattice cells. A uniform
lower growth exponent for the susceptibility gives the same power
gain for the pair and for its transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)
open scoped Topology

variable {ξ τ δ B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def width (ξ τ t : ℝ) : ℕ := ⌊(meshRadius (spacing t) : ℝ) * error ξ t ^ τ⌋₊

theorem tendsto_power (hξ : 0 < ξ) (hτ : 0 < τ) :
    Tendsto (fun t => error ξ t ^ τ) atTop (𝓝 0) := by
  have he : Tendsto (error ξ) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hξ)
  simpa only [Real.zero_rpow hτ.ne'] using he.rpow_const (Or.inr hτ.le)

theorem fine (hξ : ξ < 1) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, (spacing t).val ≤ error ξ t ^ τ := by
  simpa only [error, Real.rpow_one, spacing] using Discrete.error_power_le hξ zero_lt_one hτ

theorem tendsto_width (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) :
    Tendsto (width ξ τ) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply tendsto_atTop_mono' atTop _ (tendsto_inv_nhdsGT_zero.comp
    (show Tendsto (fun t => 2 * error ξ t ^ τ) atTop (𝓝[>] 0) from
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_power hξ hτ).const_mul 2,
        Eventually.of_forall fun t => mul_pos two_pos
          (Real.rpow_pos_of_pos (Speed.error_pos ξ t) _)⟩))
  filter_upwards [fine hξ₁ (add_pos hτ hτ)] with t h
  have hr : 0 < (meshRadius (spacing t) : ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
  have he := Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ
  rw [Real.rpow_add (Speed.error_pos ξ t)] at h
  have hi := (inv_le_iff_one_le_mul₀ hr).mp
    ((inv_meshRadius_le (spacing t)).trans (mul_le_mul_of_nonneg_left h zero_le_two))
  rw [Function.comp_apply, inv_le_iff_one_le_mul₀ (mul_pos two_pos he)]
  exact hi.trans_eq (by ring)

theorem width_bounds (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, let m := width ξ τ t
      let a := spacing t
      0 < m ∧ a.val * m ≤ 1 ∧ 2 * m + 1 ≤ meshRadius a ∧
        ((2 * m + 1 : ℕ) : ℝ) / meshRadius a ≤ 3 * error ξ t ^ τ := by
  filter_upwards [(tendsto_width hξ hξ₁ hτ).eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ),
    (tendsto_power hξ hτ).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)] with t hm ht he
  let a := spacing t
  let m := width ξ τ t
  have hr : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
  have hc : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw : (m : ℝ) ≤ meshRadius a * error ξ t ^ τ :=
    Nat.floor_le (mul_nonneg hr.le (Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ).le)
  have hd : ((2 * m + 1 : ℕ) : ℝ) ≤ meshRadius a * (3 * error ξ t ^ τ) := by
    push_cast
    linarith
  have hv : ((2 * m + 1 : ℕ) : ℝ) ≤ meshRadius a :=
    hd.trans (mul_le_of_le_one_right hr.le (by linarith))
  have hb : a.val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hs : (m : ℝ) ≤ meshRadius a := by push_cast at hv; linarith
  exact ⟨hm, (mul_le_mul_of_nonneg_left hs a.property.le).trans
    ((mul_comm _ _).trans_le (meshRadius_mul_le_one hb)), Nat.cast_le.mp hv,
    (div_le_iff₀' hr).mpr hd⟩

theorem regular_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    ∀ᶠ t in atTop, boxSum ν (2 * width ξ τ t + 1) / boxSum ν (meshRadius (spacing t)) ≤
      B * (3 : ℝ) ^ δ * error ξ t ^ (τ * δ) := by
  filter_upwards [hr, width_bounds hξ hξ₁ hτ] with t ht hw
  have hu := (div_le_iff₀ (Threshold.boxSum_pos hν _)).mpr
    (ht _ (Nat.succ_pos _) hw.2.2.1)
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hw.2.2.2 hδ.le) hB).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ).le,
    ← Real.rpow_mul (Speed.error_pos ξ t).le, mul_assoc]

theorem power (hν : IsFreeBoundaryState betaChi ν) (p : RealTest)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |portion ν (spacing t) p (width ξ τ t) (spinMoment ν (fun _ => 0))| ≤
        C * error ξ t ^ (τ * δ) ∧
      |portion ν (spacing t) p (width ξ τ t) (velocity ν (fun _ => 0))| ≤
        C * error ξ t ^ (τ * δ) := by
  obtain ⟨D, hD, hd⟩ := bound p hν
  refine ⟨D * (B * (3 : ℝ) ^ δ), by positivity, ?_⟩
  filter_upwards [regular_ratio hν hξ hξ₁ hτ hδ hB hr, width_bounds hξ hξ₁ hτ] with t ht hw
  have he := hd _ _ hw.1 hw.2.1
  rw [mul_assoc D]
  have hf := mul_le_mul_of_nonneg_left ht hD
  exact ⟨he.1.trans hf, he.2.trans hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
