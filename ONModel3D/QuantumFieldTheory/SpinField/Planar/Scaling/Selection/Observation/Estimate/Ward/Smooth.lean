module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight

/-! # One-cell translation costs at the microscopic report mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace.Source.Local (Supported samples Probe)
open Discrete.Cover (Law horizon wordRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Construction (reportScale reportScale_bound reportScale_pos reportRadius)
open Construction.Mesh (depth length sample)
open Discrete.Change (smooth radius reading)


variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {U V : Raw} {a s : Spacing} {q M r l : ℕ} {h C E B F E' : ℝ}
    {g : ℕ → ℝ} {b δ L K A J ξ σ γ t X : ℝ}

theorem terminal_reciprocal (ht : 0 ≤ t) :
    (1:ℝ) / terminal t ≤ 2 * (spacing t).val := by
  have he : Real.exp t / 2 < terminal t := Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr ht)
  have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp t / 2) he.le
  exact h.trans_eq (by simp only [spacing,Real.exp_neg]; ring)

theorem depth_cost (hg : Construction.ReportScaleBound g b δ) (hδ : ξ < δ)
    (A X J γ : ℝ) :
    ∀ᶠ t in atTop, g (terminal t) ^ 5 * depth A (g (terminal t)) ^ X *
      error ξ t ^ (-J) ≤ error ξ t ^ γ := by
  have he := Construction.Mesh.absorb_depth hg (by norm_num : (0:ℝ) < 5) A X
  filter_upwards [tendsto_terminal.eventually he,
    Discrete.report_power_le hg (by norm_num : (0:ℝ) < 5/2) hδ (γ+J)] with t hl hu
  have ht := hl.trans hu
  rw [Real.rpow_ofNat] at ht
  have hr := Speed.error_pos ξ t
  rw [Real.rpow_add hr] at ht
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ error ξ t ^ (-J))).trans_eq
    (by rw [mul_assoc,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one])

theorem probe_cost (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hV : Construction.Mesh.Local ν (smooth (radius g (terminal t)) U) l F)
    (ht : 0 ≤ t) (hn : 0 < (terminal t : ℝ)) (hg : 0 < g (terminal t))
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hB : B ≤ L * (length g (terminal t))⁻¹ ^ 3 * depth A (g (terminal t)) ^ X)
    (hcost : g (terminal t) ^ 5 * depth A (g (terminal t)) ^ X *
      error ξ t ^ (-J) ≤ error ξ t ^ γ)
    (P : Probe) (hk : ∀ j, Probe.modulus ν P (axisStep j) ≤
      K * error ξ t ^ (-J) * terminal t) :
    |Probe.evaluate hV P - Probe.evaluate hU P| ≤
      2 * (spacing t).val * (3 * L * K * error ξ t ^ γ) := by
  have he := Speed.error_pos ξ t
  rw [mul_right_comm L] at hB
  have hK' : 0 ≤ K * error ξ t ^ (-J) := by positivity
  refine (Probe.mesh_bound hν hU hV hn hg hK' hB P hk).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ 3 * L * K)) (by positivity : 0 ≤ (1:ℝ) / terminal t)
  have h₂ := mul_le_mul_of_nonneg_right (terminal_reciprocal ht)
    (by positivity : 0 ≤ 3 * L * K * error ξ t ^ γ)
  exact le_trans (le_of_eq (by ring)) (h₁.trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
