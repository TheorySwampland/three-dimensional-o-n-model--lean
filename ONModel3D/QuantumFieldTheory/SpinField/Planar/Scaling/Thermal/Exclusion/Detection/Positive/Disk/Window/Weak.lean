module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Positive

/-! Finite conditional readouts converge weakly against every
continuous test of the original critical lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

def stage (k : ℕ) : State := signal S (Nat.le_add_right h k)

theorem stage_norm (k : ℕ) : ‖stage S k‖^2 = ⟪stage S k,origin⟫_ℝ :=
  signal_norm S _

theorem stage_bound (k : ℕ) : ‖stage S k‖ ≤ 1 :=
  signal_bound S _

variable (hh : 1 ≤ h)

theorem continuous_test (H : Observable) :
    Tendsto (fun k => ⟪project0 H,stage S k - (column S).reference hh⟫_ℝ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let C := ‖H‖ + ‖project0 H‖
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : 0 < ε/(2*C+1) := by positivity
  have ha : Tendsto (fun k : ℕ => h+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left _ _) tendsto_id
  filter_upwards [ha.eventually (positive_trials h hd)] with k hk
  obtain ⟨g,hg,hδ⟩ := hk
  rw [Real.dist_eq,sub_zero]
  let hn := Nat.le_add_right h k
  refine (error S hn hh g H).trans_lt ?_
  have hu := (compressed_distance S hn g hg hh).trans
    (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hu hc).trans_lt ?_
  have ht := div_mul_cancel₀ ε (by positivity : 2*C+1 ≠ 0)
  linarith only [hd,ht]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
