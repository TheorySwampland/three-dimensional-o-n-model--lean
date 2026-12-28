module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Rate

/-! The posterior calculation takes place inside a strict subbox
of the prediction wall, at any fixed required separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (error)
open Mesh (Parameters depth)
open Response.Root (Scale)
open Response.Local (width)

variable {α κ ξ σ A h : ℝ} {n L : ℕ}

def reportBox (n : ℕ) (A h : ℝ) := Mesh.Grid.Net.reach (n*h) (depth A h)

theorem report_bounds (s : Scale n A h) :
    9*((n:ℝ)*h) ≤ reportBox n A h ∧
      (reportBox n A h:ℝ) ≤ 103*n*width A h := by
  have h₁ := s.length
  have h₂ := le_mul_of_one_le_right (by linarith : 0 ≤ (n:ℝ)*h) s.depth
  unfold reportBox Mesh.Grid.Net.reach width
  have hp : 0 ≤ 102 * (↑n * h) * depth A h :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zero_le_one.trans s.depth)
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    linarith only [h₁,h₂]
  · exact (Nat.ceil_lt_add_one hp).le.trans (by linarith only [h₁,h₂])

theorem report_tendsto (hp : Parameters α κ) (hA : 0 ≤ A) :
    Tendsto (fun t => reportBox (terminal t) A (reportScale α κ (terminal t))) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [scale hp hA,tendsto_terminal.eventually
    (hp.length.eventually_ge_atTop (m:ℝ))] with t hs hm
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [(report_bounds hs).1,hm,Nat.cast_nonneg (α := ℝ) m]

theorem ratio (s : Scale n A h) {Z : ℝ}
    (hz : (n:ℝ)/L ≤ 128 * Z) :
    (reportBox n A h:ℝ)/L ≤ (13184 * Z) * width A h := by
  have hw := mul_pos s.spacing (zero_lt_one.trans_le s.depth)
  refine (div_le_div_of_nonneg_right (report_bounds s).2 (Nat.cast_nonneg _)).trans ?_
  calc
    _ = 103 * ((n:ℝ)/L) * width A h := by ring
    _ ≤ 103 * (128 * Z) * width A h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hw.le
    _ = _ := by ring

theorem ample (hp : Parameters α κ) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    {b : ℕ} (hb : 1 ≤ b) :
    ∀ᶠ t in atTop, b * reportBox (terminal t) A (reportScale α κ (terminal t)) ≤
      predictionRadius ξ σ t := by
  have he := negligible hp hξ hδ zero_lt_one
    (show 0 < (b:ℝ)*13184 by positivity) A 1 (-(2*σ)) 0
  filter_upwards [he,scale hp hA,radius_bounds hξ hξ₁ hσ] with t ht hs hl
  have hu := mul_le_mul_of_nonneg_left (ratio hs hl.2.2) (Nat.cast_nonneg (α := ℝ) b)
  simp only [Real.rpow_one,Real.rpow_zero] at ht
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,← div_le_one (show 0 < (predictionRadius ξ σ t : ℝ) by
    exact_mod_cast (show 0 < predictionRadius ξ σ t from (by norm_num : 0 < 2).trans_le hl.1)),
    mul_div_assoc]
  exact hu.trans ((le_of_eq (by unfold width; ring)).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
