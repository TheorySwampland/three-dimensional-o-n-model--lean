module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! Column sums of the directed background kernel, as in ratio/arm.md
and thin/jump.md (9). The outer endpoint controls the denominator,
and the inner box sum alone controls the displaced two-point term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window

open MeasureTheory StatisticalMechanics
open Bridge (background)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : Finset Site} {u v : ℕ} {y z w : Site} {a d : ℝ}

def columnFactor (a d : ℝ) : ℝ := 1 + 27 * (pointFactor^2 / (d*a))

theorem columnFactor_pos (ha : 0 < a) (hd : 0 < d) : 0 < columnFactor a d := by
  unfold columnFactor
  positivity

private theorem local_sum (hν : IsFreeBoundaryState β ν)
    (hs : ∀ z ∈ S, ‖z‖ ≤ (u : ℝ) / 4) (hw : w ∈ S) :
    ∑ z ∈ S, twoPoint ν (w-z) ≤ boxSum ν u := by
  have he (z : Site) : twoPoint ν (w-z) = twoPoint ν (z-w) := by
    rw [← twoPoint_neg hν (w-z),neg_sub]
  simp_rw [he]
  apply Critical.sum_spinTwoPoint_le (twoPoint_nonneg hν)
  intro z hz
  apply Critical.mem_box_norm.mpr
  exact (norm_sub_le _ _).trans (by linarith only [hs z hz,hs w hw,norm_nonneg z])

private theorem second_term (hν : IsFreeBoundaryState β ν)
    (hu : 0 < u) (huv : u ≤ v) (ha : 0 < a) (hd : 0 < d)
    (hy : (v : ℝ) ≤ ‖y‖) (hyl : d * (a * boxDensity ν v) ≤ twoPoint ν y)
    (hz : ‖z‖ ≤ (u : ℝ) / 4) (hw : (u : ℝ) / 8 ≤ ‖w‖) :
    twoPoint ν w * twoPoint ν (y-z) / twoPoint ν y ≤
      pointFactor^2 / (d*a) * boxDensity ν u := by
  have hv := hu.trans_le huv
  have hz' : (v : ℝ) / 8 ≤ ‖y-z‖ := by
    linarith only [hy,hz,Nat.cast_le (α := ℝ) |>.mpr huv,norm_le_norm_sub_add y z,norm_nonneg z]
  have hp := pointFactor_pos
  have hU := boxDensity_pos hν hu
  have hV := boxDensity_pos hν hv
  have hw' := shell_point hν hu hw
  have h' := shell_point hν hv hz'
  calc
    _ ≤ (pointFactor * boxDensity ν u) * (pointFactor * boxDensity ν v) /
          (d * (a * boxDensity ν v)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hyl
      exact mul_le_mul hw' h' (twoPoint_nonneg hν _) (by positivity)
    _ = _ := by field_simp

theorem column_upper (hν : IsFreeBoundaryState β ν)
    (hu : 0 < u) (huv : u ≤ v) (ha : 0 < a) (hd : 0 < d)
    (hg : a * boxDensity ν v ≤ axial ν v)
    (hy : (v : ℝ) ≤ ‖y‖) (hyl : d * axial ν v ≤ twoPoint ν y)
    (hs : ∀ z ∈ S, (u : ℝ) / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ (u : ℝ) / 4)
    (hw : w ∈ S) :
    ∑ z ∈ S, background ν y z w ≤ columnFactor a d * boxSum ν u := by
  have hlo := (mul_le_mul_of_nonneg_left hg hd.le).trans hyl
  have hs' := fun z hz => (hs z hz).2
  have hc := card_upper hu hs'
  have hp := boxDensity_pos hν hu
  have hb (z : Site) : background ν y z w ≤
      twoPoint ν (w-z) + twoPoint ν w * twoPoint ν (y-z) / twoPoint ν y := by
    rw [free_unique hν free_boundary]
    exact Bridge.background_upper beta_pos y z w
  calc
    _ ≤ ∑ z ∈ S, (twoPoint ν (w-z) + pointFactor^2 / (d*a) * boxDensity ν u) :=
      Finset.sum_le_sum fun z hz => (hb z).trans (add_le_add_right
        (second_term hν hu huv ha hd hy hlo (hs' z hz) (hs w hw).1) _)
    _ ≤ boxSum ν u + 27 * (u : ℝ)^3 * (pointFactor^2 / (d*a) * boxDensity ν u) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (local_sum hν hs' hw) (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by
      unfold columnFactor boxDensity
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window
end
