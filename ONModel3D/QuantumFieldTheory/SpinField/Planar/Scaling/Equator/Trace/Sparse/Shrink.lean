module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Radius

/-! # Entry controls for sublinear tensor supports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open Stress.Fixed (prediction prediction_nonneg)
open Prediction (turn turn_support turn_bounded turn_prediction turn_integral)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

open Prediction (Shrinks)

variable {T : ℕ → Stencil} {R r : ℕ → ℕ}

theorem shrinks_gap (hr : Shrinks r (fun n => n+1)) :
    Shrinks r (fun n => gap (stride n)) := by
  intro d
  filter_upwards [hr ((2*units)*d),stride_tendsto.eventually (eventually_gt_atTop 0)]
    with n hn hs
  rw [Nat.mul_assoc] at hn
  exact (Nat.le_of_mul_le_mul_left (hn.trans (stride_upper _ hs))
    (Nat.mul_pos (by decide) units_pos)).trans (gap_ge _)

theorem shrinks_depth (hr : Shrinks r (fun n => n+1))
    (hb : ∀ᶠ n in atTop, (T n).base ≤ r n) :
    Shrinks r (fun n => depth (T n) (gap (stride n))) := by
  intro d
  have hg := shrinks_gap hr
  filter_upwards [hb,hg 2,hg (2*d)] with n hn hs ht
  rw [Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left (ht.trans (depth_lower (T n) hn hs)) (by decide)

theorem vanishing_ratio {l : ℕ → ℕ} (hr : Shrinks r l) :
    Tendsto (fun n => (r n:ℝ) / l n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / ε)
  have hd' : 0 < (d:ℝ) := (by positivity : (0:ℝ) < 1 / ε).trans hd
  filter_upwards [hr d] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  by_cases h : l n = 0
  · simpa [h]
  have h₀ : 0 < (l n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  refine lt_of_le_of_lt ?_ ((one_div_lt hd' hε).mpr hd)
  rw [div_le_div_iff₀ h₀ hd',one_mul,mul_comm]
  exact_mod_cast hn

theorem small_charge (hr : Shrinks r (fun n => n+1))
    (hb : ∀ᶠ n in atTop, (T n).base ≤ r n) {B : ℝ}
    (hR : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1)) {i : Fin 3} {M : ℝ}
    (hm : ∀ᶠ n in atTop, prediction ((T n).value i 1) (r n) ≤ M) :
    Tendsto (fun n => charge (T n) (R n) (r n) n i) atTop (𝓝 0) := by
  have hu := (vanishing_ratio (shrinks_depth hr hb)).rpow_const
    (.inr (show (0:ℝ) ≤ 1/2 by norm_num))
  rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)] at hu
  have h := (hu.mul_const M).const_mul (|B| * (2 * units))
  rw [zero_mul,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (prediction_nonneg ..))
  filter_upwards [bounded_ratio hR,hm] with n hn hp
  exact mul_le_mul ((le_abs_self _).trans hn)
    (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_nonneg (by positivity) (prediction_nonneg ..)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
