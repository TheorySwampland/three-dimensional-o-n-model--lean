module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Digit
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! The actual digit rings read the finite spin pattern, with a
uniform diameter bound for every cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory Filter StatisticalMechanics
open Scaling.Equator
open Prior (flat)
open Prior.Volume (cell cell_depends cell_close measurable_cell width width_nonneg)
open StatisticalMechanics.LayerBridge.Exterior (read)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def ringCode (k : ℕ) (Z : Finset UniqueCFT.Entropy.Sweep.Site) (p : Pattern 2 (flat Z)) :
    UniqueCFT.Entropy.Pattern (Plane.block k Z) :=
  cell k Z (fillRegion (flat Z) (fun _ => Classical.choice (nonempty_of_isProbabilityMeasure (sphereLaw 2))) p)

theorem ringCode_measurable (k : ℕ) (Z : Finset UniqueCFT.Entropy.Sweep.Site) : Measurable (ringCode k Z) :=
  (measurable_cell k Z).comp (continuous_fill (flat Z) _).measurable

theorem ringCode_read (k : ℕ) (Z : Finset UniqueCFT.Entropy.Sweep.Site) (σ : Ω) :
    ringCode k Z (read (flat Z) σ) = cell k Z σ := by
  apply cell_depends
  intro x hx
  rw [fillRegion,dite_eq_left hx]
  rfl

theorem ringCode_diameter {k : ℕ} {Z : Finset UniqueCFT.Entropy.Sweep.Site} {p q : Pattern 2 (flat Z)}
    (h : ringCode k Z p = ringCode k Z q) : dist p q ≤ width k := by
  refine (dist_pi_le_iff (width_nonneg k)).2 fun x => ?_
  have hq := cell_close h x x.property
  change ‖(p x).val - (q x).val‖ ≤ width k
  simpa only [fillRegion,dite_eq_left x.property] using hq

theorem ringCode_width : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul (2*Real.pi)
  change Tendsto (fun k : ℕ => 2*Real.pi*(1/2:ℝ)^k) atTop (𝓝 0)
  simpa only [mul_zero] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
