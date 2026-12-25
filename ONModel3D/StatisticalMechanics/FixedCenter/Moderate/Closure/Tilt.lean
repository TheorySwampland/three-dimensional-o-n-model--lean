module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Gain
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean of a function under a tilted law is bounded by its exponential
moment and the relative entropy of the tilt, moderate.md, section 8, item 2.
The tilt of one plane has a small relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_const mean_mono mean_add mean_const_mul)
open Large.Plane (localRatio charge coupling tablePartition tableWeight radius)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+}

theorem mul_le_entropy {y : ℝ} (hy : 0 < y) (x : ℝ) : y * x ≤ y * Real.log y - y + Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - Real.log y)) hy.le
  have h1 : y * Real.exp (x - Real.log y) = Real.exp x := by
    rw [Real.exp_sub, Real.exp_log hy]
    field_simp
  rw [h1] at h
  linarith only [h]

/-- The Gibbs variational inequality for a tilt which is bounded above. -/
theorem mean_tilt_le {H r F : (I → Spin N) → ℝ} (hH : Continuous H) (hr : Continuous r)
    (hF : Continuous F) {L : ℝ} (h1 : ∀ σ, 1 ≤ r σ) (hL : ∀ σ, r σ ≤ Real.exp L) :
    mean H (fun σ => r σ * F σ) ≤
      (Real.log (mean H fun σ => Real.exp (F σ)) + L) * mean H r := by
  let Z := mean H r
  let A := mean H fun σ => Real.exp (F σ)
  have hZ : 1 ≤ Z := (mean_const hH 1).symm.trans_le (mean_mono hH continuous_const hr h1)
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hA : 0 < A := by
    refine div_pos ?_ (LeeYang.partition_pos hH)
    have h2 : (fun σ => Real.exp (F σ) * Real.exp (H σ)) = fun σ => Real.exp (F σ + H σ) := by
      funext σ
      rw [Real.exp_add]
    rw [h2]
    exact LeeYang.partition_pos (hF.add hH)
  have hp (σ : I → Spin N) :
      r σ * F σ ≤ (Real.log A + L - 1) * r σ + Z / A * Real.exp (F σ) := by
    have hrp : 0 < r σ := zero_lt_one.trans_le (h1 σ)
    have h2 := mul_le_entropy (div_pos hrp hZ0) (F σ - Real.log A)
    have h3 : Real.log (r σ / Z) ≤ L := by
      rw [Real.log_div hrp.ne' hZ0.ne']
      have h4 := (Real.log_le_iff_le_exp hrp).mpr (hL σ)
      linarith only [h4, Real.log_nonneg hZ]
    have h5 := mul_le_mul_of_nonneg_left h3 (div_pos hrp hZ0).le
    have h6 : Real.exp (F σ - Real.log A) = Real.exp (F σ) / A := by
      rw [Real.exp_sub, Real.exp_log hA]
    rw [h6] at h2
    have h7 : r σ / Z * (F σ - Real.log A) ≤ r σ / Z * L - r σ / Z + Real.exp (F σ) / A := by
      linarith only [h2, h5]
    have h8 := mul_le_mul_of_nonneg_left h7 hZ0.le
    have h9 : Z * (r σ / Z * (F σ - Real.log A)) = r σ * F σ - Real.log A * r σ := by
      field_simp
    have h10 : Z * (r σ / Z * L - r σ / Z + Real.exp (F σ) / A) =
        L * r σ - r σ + Z / A * Real.exp (F σ) := by
      field_simp
    rw [h9, h10] at h8
    linarith only [h8]
  have hc1 : Continuous fun σ => (Real.log A + L - 1) * r σ := continuous_const.mul hr
  have hc2 : Continuous fun σ => Z / A * Real.exp (F σ) := continuous_const.mul hF.rexp
  have h := mean_mono hH (hr.mul hF) (hc1.add hc2) hp
  have he : mean H (fun σ => (Real.log A + L - 1) * r σ + Z / A * Real.exp (F σ)) =
      (Real.log A + L - 1) * Z + Z / A * A := by
    rw [mean_add H hc1 hc2 hH, mean_const_mul, mean_const_mul]
  refine h.trans ?_
  change mean H (fun σ => (Real.log A + L - 1) * r σ + Z / A * Real.exp (F σ)) ≤ _
  rw [he, div_mul_cancel₀ _ hA.ne']
  change _ ≤ (Real.log A + L) * Z
  linarith only

variable {a b : Fin N} {u v : E → I} {J : E → ℝ}

/-- The density of the tilt of one plane is bounded by the contact energy. -/
theorem localRatio_le (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (σ : I → Spin N) :
    localRatio a b u v J 0 t σ ≤ Real.exp (∑ e, J e * (Real.cosh (t e) - 1)) := by
  let q := charge (I := I) u v
  let A := coupling a b u v J 0 σ
  let R := ∑ e, J e * (Real.cosh (t e) - 1)
  have hA (k) : 0 ≤ A k := Large.Plane.coupling_nonneg u v hJ (fun _ => le_rfl) σ k
  have hA1 (e : E) : A (.inl e) ≤ J e := by
    have hr (s : Spin N) : radius a b s ≤ 1 := Large.Plane.radius_le_one s
    exact mul_le_of_le_one_right (hJ e) ((mul_le_mul (hr _) (hr _) (Large.Plane.radius_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hi {F : (I → Circle) → ℝ} (hF : Continuous F) : Integrable F (XY.product I) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [localRatio, div_le_iff₀ (XY.partition_pos _ _ _), Large.Plane.re_tablePartition,
    XY.partition, ← integral_const_mul]
  refine integral_mono (hi (Complex.continuous_re.comp (Large.Plane.continuous_tableWeight _ _ _)))
    (hi (continuous_const.mul (XY.continuous_angleWeight _ _ _))) fun x => ?_
  dsimp only
  rw [Large.Plane.re_tableWeight, XY.angleWeight, ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans ?_
  rw [Real.exp_le_exp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Real.cosh_zero, mul_one, Pi.one_apply]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add_left (Finset.sum_le_sum fun e _ => ?_) _
  have hc : 0 ≤ Real.cosh (t e) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
  have hx : XY.re (charge u v (.inl e) x) ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg (hA (.inl e)) hc)
  have h2 := mul_le_mul_of_nonneg_right (hA1 e) hc
  change A (.inl e) * Real.cosh (t e) * XY.re (charge u v (.inl e) x) ≤
    J e * (Real.cosh (t e) - 1) + A (.inl e) * XY.re (charge u v (.inl e) x)
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
