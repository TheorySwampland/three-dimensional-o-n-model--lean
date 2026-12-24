module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Ring

/-! The gain of one plane. The ratio of the partition functions is even and
logarithmically convex in the table, at least one, and controlled by doubling.
Its logarithm is at least half of the curvature,
continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {U : (I → Spin N) → ℝ}

/-- One plane as a family. -/
def single (hab : a ≠ b) : Family N Unit where
  first _ := a
  second _ := b
  ne _ := hab
  separate l m h := absurd (Subsingleton.elim l m) h

theorem ratio_eq_mean (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hU : Visible hab U) (hc : Continuous U)
    (t : E → ℝ) :
    ratio u v J a b (energy a u v J 0 U) t =
      mean (energy a u v J 0 U) (localRatio a b u v J 0 t) := by
  have h := familyRatio_eq (u := u) (v := v) (single hab) hJ (fun _ => hU) hc (fun _ => t) a
  have hp : product (single hab) u v J (fun _ => t) Finset.univ =
      localRatio (N := N) (I := I) a b u v J 0 t := by
    funext σ
    simp [product, single]
  rw [hp] at h
  rw [← h]
  simp [familyRatio, single, ratio]

variable (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hU : Visible hab U) (hc : Continuous U)
include hab hJ hU hc

theorem one_le_ratio (t : E → ℝ) : 1 ≤ ratio u v J a b (energy a u v J 0 U) t := by
  rw [ratio_eq_mean hab hJ hU hc]
  have hH := continuous_energy (a := a) (u := u) (v := v) (J := J) (h := 0) hc
  exact (LayerBridge.Capacity.mean_const hH 1).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const (continuous_localRatio t)
      (one_le_localRatio hJ (fun _ => le_rfl) t))

theorem gain_nonneg (t : E → ℝ) : 0 ≤ gain u v J a b (energy a u v J 0 U) t :=
  Real.log_nonneg (one_le_ratio hab hJ hU hc t)

theorem ratio_neg (t : E → ℝ) :
    ratio u v J a b (energy a u v J 0 U) (-t) = ratio u v J a b (energy a u v J 0 U) t := by
  rw [ratio_eq_mean hab hJ hU hc, ratio_eq_mean hab hJ hU hc]
  exact congrArg _ (funext fun σ => localRatio_neg t σ)

/-- Midpoint logarithmic convexity in the table. -/
theorem ratio_midpoint (s t : E → ℝ) :
    ratio u v J a b (energy a u v J 0 U) (fun e => (s e + t e) / 2) ^ 2 ≤
      ratio u v J a b (energy a u v J 0 U) s * ratio u v J a b (energy a u v J 0 U) t := by
  let H := energy a u v J 0 U
  have hH : Continuous H := continuous_energy hc
  let A := localRatio (N := N) (I := I) a b u v J 0 s
  let B := localRatio (N := N) (I := I) a b u v J 0 t
  let C := localRatio (N := N) (I := I) a b u v J 0 (fun e => (s e + t e) / 2)
  have hA : Continuous A := continuous_localRatio s
  have hB : Continuous B := continuous_localRatio t
  have hC : Continuous C := continuous_localRatio _
  rw [ratio_eq_mean hab hJ hU hc, ratio_eq_mean hab hJ hU hc, ratio_eq_mean hab hJ hU hc]
  have hq (x : ℝ) : 0 ≤ mean H A * (x*x) + (-2 * mean H C) * x + mean H B := by
    have h : 0 ≤ mean H (fun σ => x^2 * A σ + (-2 * x) * C σ + B σ) := by
      refine (LayerBridge.Capacity.mean_const hH 0).symm.trans_le
        (LayerBridge.Capacity.mean_mono hH continuous_const
          (((continuous_const.mul hA).add (continuous_const.mul hC)).add hB) fun σ => ?_)
      have hAs : 0 < A σ := zero_lt_one.trans_le (one_le_localRatio hJ (fun _ => le_rfl) s σ)
      have hm : C σ^2 ≤ A σ * B σ := localRatio_midpoint hJ (fun _ => le_rfl) s t σ
      refine nonneg_of_mul_nonneg_right ?_ hAs
      nlinarith only [hm, sq_nonneg (x * A σ - C σ)]
    rw [LayerBridge.Capacity.mean_add H (F := fun σ => x^2 * A σ + (-2 * x) * C σ) (G := B)
      ((continuous_const.mul hA).add (continuous_const.mul hC)) hB hH,
      LayerBridge.Capacity.mean_add H (F := fun σ => x^2 * A σ) (G := fun σ => (-2 * x) * C σ)
        (continuous_const.mul hA) (continuous_const.mul hC) hH,
      LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_const_mul] at h
    linarith only [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

/-- Doubling the table raises the ratio to at least its fourth power. -/
theorem ratio_double (t : E → ℝ) :
    ratio u v J a b (energy a u v J 0 U) t ^ 4 ≤
      ratio u v J a b (energy a u v J 0 U) (fun e => 2 * t e) := by
  let H := energy a u v J 0 U
  have hH : Continuous H := continuous_energy hc
  have hA : Continuous (localRatio (N := N) (I := I) a b u v J 0 t) := continuous_localRatio t
  rw [ratio_eq_mean hab hJ hU hc, ratio_eq_mean hab hJ hU hc]
  have h1 := LayerBridge.Capacity.sq_mean_le hH hA
  have h2 := LayerBridge.Capacity.sq_mean_le hH (hA.pow 2)
  calc
    _ = (mean H (localRatio a b u v J 0 t)^2)^2 := by ring
    _ ≤ (mean H (fun σ => localRatio a b u v J 0 t σ^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ mean H (fun σ => (localRatio a b u v J 0 t σ^2)^2) := h2
    _ ≤ _ := LayerBridge.Capacity.mean_mono hH ((hA.pow 2).pow 2) (continuous_localRatio _)
      fun σ => by
        rw [← pow_mul]
        exact localRatio_double hJ (fun _ => le_rfl) t σ

theorem curvature_nonneg (t : E → ℝ) : 0 ≤ curvature u v J a b (energy a u v J 0 U) t := by
  rw [← mean_localCurvature hab hU hc]
  have hH := continuous_energy (a := a) (u := u) (v := v) (J := J) (h := 0) hc
  exact (LayerBridge.Capacity.mean_const hH 0).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const (continuous_localCurvature hab t)
      (localCurvature_nonneg hJ (fun _ => le_rfl) t))

/-- The lower bound of the gain by the curvature. -/
theorem half_curvature_le_gain (t : E → ℝ) :
    curvature u v J a b (energy a u v J 0 U) t / 2 ≤ gain u v J a b (energy a u v J 0 U) t := by
  have h := sum_curvature_le_log (u := u) (v := v) (single hab) hJ (fun _ => hU) hc (fun _ => t) a
  simpa [familyRatio, single, ratio, gain] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
