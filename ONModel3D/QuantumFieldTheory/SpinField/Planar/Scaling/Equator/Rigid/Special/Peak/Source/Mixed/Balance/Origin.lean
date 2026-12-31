module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Result
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar surrounded by a small distant cluster determines every
centered Ward identity by analytic continuation in the spectator positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Planar.Stress (Tensor)
open Planar.Stress.Fixed.Construction.Response (transpose_integrable)
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge)
open scoped ContDiff Topology

variable {T : Point 2 → Tensor} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {U : Set (Point 2)} {m : ℕ} {z : Config 2 m}

open Critical NonGaussian
open Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (beyond Mark Free₀ tensorAt)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge_zero_view density_support Decays)
open Selection.Network.Eliminate.Origin.Cap

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} (K : Column g) (A : Table u ν t X) (hx : Scalar u t X)
    (v : Fin m → Symbol) {r : ℝ}

open Insertion (axisPoint)
local notation "jet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
variable (hP : g.Q ∈ primaryLaws ν g.F g.p)


structure Centered (z : Config 2 m) : Prop where
  time : Holds K hx v (fun _ => QFTInfra.CFT.axis 2)
    (fun w => fderiv ℝ (Probe.scalarValue A v w) 0 (QFTInfra.CFT.axis 2)) z
  scale : Holds K hx v id (fun w => 3 * Probe.scalarValue A v w 0) z
  angular : ∀ i : Fin 3, i ≠ 2 → Holds K hx v (Probe.angular 2 i) (fun _ => 0) z
  special : Holds K hx v jet (fun _ => 0) z

def Patch : Prop :=
  ∀ z ∈ slice m, (∀ i, ‖z i - axisPoint 1‖ < 1/128) → Centered K A hx v z

variable {K A hx v} (h : Patch K A hx v)

include hP h in
theorem everywhere (hz : z ∈ slice m) : Centered K A hx v z := by
  have hp : (0:ℝ) < 1/128 := by norm_num
  have hc : 1/128 ≤ ‖axisPoint 1‖ := by norm_num [axisPoint,Pi.norm_single]
  refine ⟨?_,?_,?_,?_⟩
  · exact continue_head K A hx v hP (mode_constant (QFTInfra.CFT.axis 2))
      (head_derivative A v none (QFTInfra.CFT.axis 2)) hp hc (fun _ hi h' => (h _ hi h').time) hz
  · have ha : AnalyticOnNhd ℝ (fun w => 3 * Probe.scalarValue A v w 0) (slice m) :=
      fun _ hi => analyticAt_const.mul (head_value A v (a := none) _ hi)
    exact continue_head K A hx v hP mode_id ha hp hc (fun _ hi h' => (h _ hi h').scale) hz
  · intro i hi
    exact continue_head K A hx v hP (mode_angular 2 i) (J := fun _ => 0)
      (fun _ _ => analyticAt_const) hp hc (fun _ hz' h' => (h _ hz' h').angular i hi) hz
  · exact continue_head K A hx v hP mode_special (J := fun _ => 0)
      (fun _ _ => analyticAt_const) hp hc (fun _ hi h' => (h _ hi h').special) hz

include A hP in
theorem away (hz : z ∈ slice m) : Probe.AwayZero K hx v z :=
  fun i _ hs hc hg => conserved K A hx (Fin.cons none v) hP hz (mode_constant (QFTInfra.CFT.axis i)) hs hc hg

include hP h in
theorem scale_head : HeadLaw K hx A none v id (fun _ => 3) := by
  refine scalar K A hx v mode_id ?_ hP
  intro w hw x
  exact Probe.dilate K hx A v w hw (fun _ hv => (everywhere hP h hv).time)
    (away (A := A) hP hw) (everywhere hP h hw).scale x

include hP h in
theorem special_head : HeadLaw K hx A none v jet (fun x => 3 * (2*x 2)) := by
  refine scalar K A hx v mode_special ?_ hP
  intro w hw x
  have hs := everywhere hP h hw
  exact Probe.special K hx A v w hw (fun _ hv => (everywhere hP h hv).time)
    (away (A := A) hP hw) hs.scale hs.angular hs.special x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
