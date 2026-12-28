module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tests

/-! Finite angular measurements and a vacuum overlap identify
the fixed-rim reference in a common physical frame. -/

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

open Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Disk.Cone (Tests Reads Realizes)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {k : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {F : Frame P (u : Filter ι)} {R : (ι → State) → P.E → Prop} {o r : P.E}

def Measurements (u : Ultrafilter ι) (R : (ι → State) → P.E → Prop)
    (V : ∀ i, Mask (d i)) (k : ι → ℕ) (r : P.E) : Prop :=
  ∀ w y, R w y →
    Tendsto (fun i => ∫ σ, amplitude (V i) (k i) σ * value (w i) σ ∂vacuum)
      (u : Filter ι) (𝓝 ⟪r,y⟫_ℝ)

theorem recorded (hm : Measurements u R V k r) (ht : Tests F R)
    (ho : R (fun _ => origin) o) (hx : ⟪r,o⟫_ℝ = ‖r‖^2) :
    Realizes F (fun i => stage (V i) (k i)) r := by
  refine ht.read_projection ho ?_ (fun _ => (stage_norm ..).symm) hx
  intro w y hy
  exact (hm w y hy).congr fun i => (signal_test (V i) _ (w i)).symm

theorem reference (hk : ∀ᶠ i in u, Calibrated (V i) (k i))
    (hm : Measurements u R V k r) (ht : Tests F R)
    (ho : R (fun _ => origin) o) (hx : ⟪r,o⟫_ℝ = ‖r‖^2)
    (hn : Tendsto d (u : Filter ι) atTop) (hd : ∀ i, 1 ≤ d i) :
    Realizes F (fun i => (column (V i)).reference (hd i)) r := by
  have ha : Tendsto (fun i => accuracy (d i)) (u : Filter ι) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have hb := ha.add (recorded hm ht ho hx)
  rw [zero_add] at hb
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hb
  filter_upwards [hk] with i hi
  let x := Cross.Plane.embed (stage (V i) (k i))
  refine (dist_triangle _ x _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm]
  exact (Cross.Plane.embed.dist_map _ _).le.trans (calibrated_distance _ (hd i) hi)

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
