module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Rectangle

/-! The angular tests require only restricted Gibbs integrals
and the overlap identity on each limiting event. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {P : Fiber} {F : Frame P (u : Filter ι)}

open Disk.Cone (Tests Reads)
open CenterPlane (observed)
open Cross.Plane (value)
open Split (Total)

variable [CompleteSpace P.E] {R : (ι → State) → P.E → Prop}
  {e : ∀ i, Rectangle (d i)} {o x y : P.E}

/-- These are solely scalar integral conditions on actual
measurable events and the named total probes. -/
def Signal (R : (ι → State) → P.E → Prop) (u : Ultrafilter ι) (o : P.E)
    (t : ι → Set (SpinConfiguration 2)) (x : P.E) : Prop :=
  ⟪x,o⟫_ℝ = ‖x‖^2 ∧ ∀ w y, R w y →
    Tendsto (fun i => ∫ σ in t i, value (w i) σ ∂vacuum) (u : Filter ι) (𝓝 ⟪x,y⟫_ℝ)

theorem Signal.realizes {t : ι → Set (SpinConfiguration 2)} (hr : Signal R u o t x)
    (hm : ∀ i, MeasurableSet[observed 2 (plane 0)] (t i))
    (ht : Tests F R) (ho : R (fun _ => origin) o) :
    Realizes F (fun i => restrict (hm i) origin) x := by
  refine ht.read_projection ho ?_ (fun _ => restrict_overlap _) hr.1
  intro w z hw
  exact (hr.2 w z hw).congr fun i => (restrict_test _ _).symm

def Recorded (R : (ι → State) → P.E → Prop) (u : Ultrafilter ι) (o : P.E)
    (e : ∀ i, Rectangle (d i)) (y : P.E) : Prop :=
  (∃ x, Signal R u o (fun i => (e i).first) x) ∧ Signal R u o (fun i => (e i).both) y

def Separating (R : (ι → State) → P.E → Prop) (u : Ultrafilter ι) (o : P.E)
    (d : ι → ℕ) : Prop :=
  ∀ z : P.E, (∀ (e : ∀ i, Rectangle (d i)) y, Recorded R u o e y → ⟪y,z⟫_ℝ = 0) → z = 0

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
