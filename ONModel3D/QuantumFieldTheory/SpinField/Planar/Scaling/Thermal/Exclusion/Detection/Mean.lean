module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale

/-! Test the inner preparation at an arbitrarily large fixed physical
radius. A single deletion with exterior observable one then controls
its mean under the critical free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate
open Wall (vacuum)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair} {d A : ℝ}

theorem mean (h : SourceBounds l N P d A) (ht : Current.BoundedTwist) (hd : 0 < d)
    (hn : Tendsto N l atTop) :
    Tendsto (fun i => ∫ σ, (P i).X σ ∂vacuum) l (𝓝 0) := by
  obtain ⟨C,hC,hcut⟩ := Delete.Source.joint ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs : Tendsto (fun r : ℕ => C * (A / (r : ℝ)^d)) atTop (𝓝 0) := by
    have H := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
    have H' : Tendsto (fun r : ℕ => A / (r : ℝ)^d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop H
    simpa only [mul_zero] using H'.const_mul C
  obtain ⟨r,hr,hsmall⟩ := ((eventually_ge_atTop 1).and (hs.eventually_lt_const hε)).exists
  have ht' : Tendsto (fun n : ℕ => (↑(r*n : ℕ) : ℝ) / n) atTop (𝓝 (r : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  filter_upwards [hn.eventually (eventually_ge_atTop 4),
    h.test (fun n => r*n) r (Nat.cast_pos.mpr hr) ht'] with i hi hread
  have h₀ : 4 ≤ r * N i := hi.trans (Nat.le_mul_of_pos_left _ hr)
  have hu := hcut h₀ (P i).X 1 hread.1 (fun _ _ _ => rfl)
    (P i).near_nonneg (fun _ => zero_le_one)
  have one : (∫ σ, Delete.Source.density (r*N i) σ ∂vacuum) = 1 :=
    Door.integral_factor ..
  simp only [ContinuousMap.one_apply,mul_one,one] at hu
  have hnon : 0 ≤ ∫ σ, (P i).X σ ∂vacuum := integral_nonneg (P i).near_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  exact lt_of_le_of_lt (hu.trans (mul_le_mul_of_nonneg_left hread.2.2.1 hC.le)) hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds
