module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Apply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Undo both physical normalizations in the integrated
translation formula. The magnetic center may lie off-grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

open Insertion (Frame kernel)
variable {F : Frame}

theorem sensor_const (a : Spacing) (d : Fin 2) (c : ℝ) (g : Point 2 → ℝ) (x : Point 2) :
    sensor a d (fun y => c * g y) x = c • sensor a d g x := by
  funext σ
  simp only [sensor,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul]

def multiplier (F : Frame) (z : Spacing → Spacing) (n : ℕ) :=
  ratio (spacing F.t) n ^ 2 / ((z (mesh n)).val * amp F.ν F.t)

theorem multiplier_pos (F : Frame) (z : Spacing → Spacing) (n : ℕ) :
    0 < multiplier F z n :=
  div_pos (pow_pos (ratio_pos ..) _) (mul_pos (z _).property (amp_pos ..))

theorem offset_eq (hρ : 0 < F.ρ) (z : Spacing → Spacing) (n : ℕ)
    (i : Fin 3) (x : Point 2) (X : Observable) :
    derivative F x i - (ratio (spacing F.t) n)⁻¹ • X * F.point x =
      multiplier F z n • offset X z n i 0 (density hρ (spacing F.t) n x)
        (density_compact hρ (spacing F.t) n x) 0 := by
  let a := spacing F.t
  have hr := ratio_pos a n
  have hz : 0 < (z (mesh n)).val := (z (mesh n)).property
  have ha := amp_pos F.ν F.t
  rw [derivative_sensor hρ,point_sensor,offset,
    read_scaled z a n 0 _ (density_axis hρ a n x i),sensor_const,
    read_scaled z a n 0 _ (show ⇑(density hρ a n x) = pull a n x (kernel F.ρ) from rfl)]
  funext σ
  simp only [multiplier,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.neg_apply,smul_eq_mul]
  unfold a at hr ⊢
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
