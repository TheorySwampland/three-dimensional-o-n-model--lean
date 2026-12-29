module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.Tactic.Ring

/-! The vanishing physical half-height of the strip leaves the
ratio of the physical clock intervals unchanged. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Critical Filter
open Scaling.Equator.Loop.Time.Light
open scoped Topology

theorem gap_limit {a : ℕ → Spacing} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (ht : Tendsto t U atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) {K : Set ℂ} (A : Strip a K)
    {c d s : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    Tendsto (fun n => ((Plane.count t s n + A.w n / 2 : ℕ) : ℝ) /
      ((min (Plane.count t c n) (Plane.count t d n) : ℕ) : ℝ)) U (𝓝 (s / min c d)) := by
  let v (n : ℕ) : ℝ := (Real.exp (t n)/2)⁻¹
  have hv (n : ℕ) : v n = 2*(a n).val := by
    change (Real.exp (t n)/2)⁻¹ = _
    rw [inv_div,he n,div_eq_mul_inv]
  have hv_pos (n : ℕ) : 0 < v n := by
    rw [hv]
    exact mul_pos zero_lt_two (a n).property
  have htick {u : ℝ} (hp : 0 < u) :
      Tendsto (fun n => (Plane.count t u n : ℝ)*v n) U (𝓝 u) :=
    (Energy.tick_limit hp).comp ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)
  have hheight : Tendsto (fun n => ((A.w n / 2 : ℕ) : ℝ)*v n) U (𝓝 0) := by
    have h := (A.height.mono_left hu).const_mul (2:ℝ)
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hv_pos n).le)
      (.of_forall fun n => ?_) (by simpa only [mul_zero] using h)
    calc
      _ ≤ (A.w n : ℝ)*v n := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.div_le_self _ _)) (hv_pos n).le
      _ = 2*((A.w n : ℝ)*(a n).val) := by rw [hv]; ring
  have hnum : Tendsto (fun n => ((Plane.count t s n + A.w n / 2 : ℕ) : ℝ)*v n) U (𝓝 s) := by
    simpa only [Nat.cast_add,add_mul,add_zero] using (htick hs).add hheight
  have hden : Tendsto (fun n =>
      ((min (Plane.count t c n) (Plane.count t d n) : ℕ) : ℝ)*v n) U (𝓝 (min c d)) := by
    refine ((htick hc).min (htick hd)).congr fun n => ?_
    rw [Nat.cast_min,min_mul_of_nonneg _ _ (hv_pos n).le]
  refine (hnum.div hden (lt_min hc hd).ne').congr fun n => ?_
  exact mul_div_mul_right _ _ (hv_pos n).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
