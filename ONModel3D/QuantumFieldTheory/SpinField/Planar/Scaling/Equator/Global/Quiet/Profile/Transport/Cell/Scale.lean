module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Integral
import Mathlib.Tactic.FieldSimp

/-! The physical field uses a floor and the measured detector
uses nearest-site cells. Translate by exactly half a physical
mesh before rescaling the point window. -/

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

def halfStep (a : Spacing) : Point 2 := fun _ => a.val / 2

def ratio (a : Spacing) (n : ℕ) := a.val / (mesh n).val

theorem ratio_pos (a : Spacing) (n : ℕ) : 0 < ratio a n :=
  div_pos a.property (mesh n).property

theorem ratio_mul (a : Spacing) (n : ℕ) : ratio a n * (mesh n).val = a.val :=
  div_mul_cancel₀ _ (mesh n).property.ne'

theorem cell_shift (a : Spacing) (y : Point 2) :
    Collision.cell a (a.val • y + halfStep a) = nearest y := by
  funext i
  change ⌊(a.val * y i + a.val / 2) / a.val⌋ = ⌊y i + 1/2⌋
  rw [add_div,mul_div_cancel_left₀ _ a.property.ne',div_right_comm,div_self a.property.ne']

def sampledSpin (a : Spacing) (d : Fin 2) (σ : SpinConfiguration 2) (y : Point 2) :=
  (σ (Collision.cell a y)).val d

def sensor (a : Spacing) (d : Fin 2) (g : Point 2 → ℝ) (x : Point 2) : Observable :=
  fun σ => ∫ y, sampledSpin a d σ y * g (x-y)

def pull (a : Spacing) (n : ℕ) (x : Point 2) (g : Point 2 → ℝ) (y : Point 2) :=
  g (x - (ratio a n • y + halfStep a))

theorem sensor_integral (a : Spacing) (d : Fin 2) (g : Point 2 → ℝ) (x : Point 2)
    (σ : SpinConfiguration 2) :
    sensor a d g x σ = a.val^3 * ∫ y : Point 2, g (x - (a.val • y + halfStep a)) *
      (σ (nearest y)).val d := by
  let G (y : Point 2) := sampledSpin a d σ (y + halfStep a) * g (x - (y + halfStep a))
  have he := Measure.integral_comp_smul_of_nonneg volume G _ (hR := a.property.le)
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [hd,smul_eq_mul] at he
  have ht : sensor a d g x σ = ∫ y, G y :=
    (integral_add_right_eq_self (fun y => sampledSpin a d σ y * g (x-y)) (halfStep a)).symm
  have hw (y : Point 2) : G (a.val • y) =
      g (x - (a.val • y + halfStep a)) * (σ (nearest y)).val d := by
    unfold G
    rw [sampledSpin,cell_shift,mul_comm]
  simp only [hw] at he
  rw [ht,he,mul_inv_cancel_left₀ (pow_ne_zero _ a.property.ne')]

theorem read_scaled (z : Spacing → Spacing) (a : Spacing) (n : ℕ) (d : Fin 2)
    (hf : HasCompactSupport ⇑f) {g : Point 2 → ℝ} (he : ⇑f = pull a n x g) :
    smoothed z n d f hf 0 =
      ((z (mesh n)).val / ratio a n ^ 3) • sensor a d g x := by
  funext σ
  rw [read_integral,Pi.smul_apply,smul_eq_mul,sensor_integral,he]
  simp only [pull,smul_smul,ratio_mul]
  have ha : 0 < a.val := a.property
  have hb : 0 < (mesh n).val := (mesh n).property
  unfold ratio
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
