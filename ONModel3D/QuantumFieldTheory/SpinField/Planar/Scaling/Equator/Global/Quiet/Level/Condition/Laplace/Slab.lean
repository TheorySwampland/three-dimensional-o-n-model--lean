module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Trim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A smooth nonnegative error window covers the omitted values
right up to time zero. Its energy goes to zero because the limiting
measure of the time-zero plane is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Critical Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Level.Strong (trimmed trimmed_compact trim_smooth trimmed_eq_on trim_nonneg trim_le)
open scoped Topology ContDiff

variable {Δ A c : ℝ} {H : Point 2 → ℝ} {Q : FieldLaw 2}

def cover (Δ A : ℝ) (n : ℕ) (x : Point 2) :=
  trimmed n (fun y => A * Sphere.weight (3-Δ) y) x * (1-curb n x) * (1-curb n (-x))

theorem cover_smooth (Δ A : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cover Δ A n) :=
  (((contDiff_const.mul (Sphere.smooth_weight _)).mul (trim_smooth n)).mul
    (contDiff_const.sub (curb_smooth n))).mul
      (contDiff_const.sub ((curb_smooth n).comp contDiff_neg))

theorem cover_compact (Δ A : ℝ) (n : ℕ) : HasCompactSupport (cover Δ A n) :=
  ((trimmed_compact (fun y => A * Sphere.weight (3-Δ) y) n).mul_right).mul_right

def slab (Δ A : ℝ) (n : ℕ) : RealTest := (cover_compact Δ A n).toSchwartzMap (cover_smooth Δ A n)

theorem slab_apply (Δ A : ℝ) (n : ℕ) (x : Point 2) : slab Δ A n x = cover Δ A n x := rfl

theorem slab_window (hA : 0 ≤ A) (Δ : ℝ) (n : ℕ) : Collision.Window (slab Δ A n) := by
  refine ⟨cover_compact _ _ _,fun x => ?_⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA (Sphere.weight_pos _ _).le)
    (trim_nonneg n x)) (sub_nonneg.mpr (curb_le n x))) (sub_nonneg.mpr (curb_le n (-x)))

theorem slab_bound (hA : 0 ≤ A) (Δ : ℝ) (n : ℕ) (x : Point 2) :
    |slab Δ A n x| ≤ A * Sphere.weight (3-Δ) x := by
  rw [abs_of_nonneg ((slab_window hA Δ n).2 x),slab_apply,cover,trimmed]
  have h₁ := mul_nonneg hA (Sphere.weight_pos (3-Δ) x).le
  have h₂ := mul_nonneg h₁ (trim_nonneg n x)
  exact (mul_le_of_le_one_right (mul_nonneg h₂ (sub_nonneg.mpr (curb_le _ _)))
    (sub_le_self _ (curb_nonneg _ _))).trans ((mul_le_of_le_one_right h₂
      (sub_le_self _ (curb_nonneg _ _))).trans (mul_le_of_le_one_right h₁ (trim_le _ _)))

theorem slab_end (Δ A : ℝ) :
    ∀ᵐ x : Point 2, ∀ᶠ n in atTop, slab Δ A n x = 0 := by
  have hp := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  rw [← volume_pi] at hp
  have hn : ∀ᵐ x : Point 2, x 0 ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hp)
  filter_upwards [hn] with x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [curb_eventually (x := -x) (show 0 < -x 0 from neg_pos.mpr h)] with n hn
    rw [slab_apply,cover,hn,sub_self,mul_zero]
  filter_upwards [curb_eventually (x := x) h] with n hn
  rw [slab_apply,cover,hn,sub_self,mul_zero,zero_mul]

theorem slab_energy (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A) :
    Tendsto (fun n => energy Δ (slab Δ A n)) atTop (𝓝 0) := by
  let B := fun x : Point 2 × Point 2 => A^2 * Sphere.envelope Δ x
  have hh := tendsto_integral_filter_of_dominated_convergence B
    (F := fun n (x : Point 2 × Point 2) =>
      Collision.powerKernel Δ x.1 x.2 * slab Δ A n x.1 * slab Δ A n x.2)
    (f := fun _ => (0:ℝ)) (l := atTop)
    (.of_forall fun n => (dominated_integrable hΔ (slab Δ A n).continuous.measurable
      (slab_bound hA Δ n)).aestronglyMeasurable)
    (.of_forall fun n => .of_forall (dominated_le hΔ.1 (slab_bound hA Δ n)))
    ((Sphere.envelope_integrable hΔ).const_mul _) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (slab_end Δ A)] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      rw [hn,mul_zero,zero_mul])
  rw [integral_zero] at hh
  exact hh

theorem slab_limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A) :
    Tendsto (fun n => reading hu (slab Δ A n)) atTop (𝓝 0) := by
  have h := (slab_energy hΔ hA).sqrt
  rw [Real.sqrt_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h.congr fun n => ?_)
  rw [sub_zero,← reading_sq hu,Real.sqrt_sq (norm_nonneg _)]

theorem cover_bound (h : Upper (3-Δ) A H) (hk : HasCompactSupport H) :
    ∀ᶠ n in atTop, ∀ x : Point 2, 0 ≤ x 0 →
      H x ≤ h.cut n x + slab Δ A n x := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  filter_upwards [trimmed_eq_on (fun x => A * Sphere.weight (3-Δ) x) R] with n hn x hx
  have hz : curb n (-x) = 0 :=
    curb_zero ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hx)).trans zero_le_one)
  rw [Upper.cut_apply,slab_apply,cover,hz,sub_zero,mul_one]
  have he : H x ≤ trimmed n (fun y => A * Sphere.weight (3-Δ) y) x := by
    by_cases hh : H x = 0
    · have hw := (h.nonneg x).trans (h.le x)
      exact hh.trans_le (mul_nonneg hw (trim_nonneg n x))
    rw [hn x (hR x (subset_tsupport H hh))]
    exact h.le x
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (curb_le n x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
end
