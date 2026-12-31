module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilation.Decay
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar and magnetic isolated charges combine into both
infinitesimal identities for the entire mixed table. -/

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


def Full : Prop := ∀ {m : ℕ} (v : Fin m → Symbol), Patch K A hx v

variable {K A hx} (h : Full K A hx)

include hP h in
theorem Full.scale : Cloud.ScaleWard A v (3-K.Δ) := by
  intro z hz
  refine equation K A hx v hP (d := fun a _ => Cloud.dimension (3-K.Δ) a)
    mode_id (fun _ h' => Dilation.linear_limit h' continuous_id (fun _ _ _ => rfl)) ?_ hz
  intro n a w
  cases a with
  | none => exact scale_head hP (h w)
  | some l =>
    simp only [Cloud.dimension,sub_sub_cancel]
    exact spin K A hx w hP l mode_id (fun _ => analyticAt_const) (rate_id K.Δ)

include hP h in
theorem Full.special : Cloud.SpecialWard A v (3-K.Δ) := by
  intro z hz
  refine equation K A hx v hP (d := fun a x => Cloud.dimension (3-K.Δ) a * (2*x 2))
    mode_special (fun _ h' => h'.limit 1) ?_ hz
  intro n a w
  cases a with
  | none => exact special_head hP (h w)
  | some l =>
    simp only [Cloud.dimension,sub_sub_cancel]
    refine spin K A hx w hP l mode_special ?_ (rate_special K.Δ)
    intro x
    exact analyticAt_const.mul (analyticAt_const.mul
      ((ContinuousLinearMap.proj 2 : Point 2 →L[ℝ] ℝ).analyticAt x))

include hP h in
theorem Full.turn (p : Point 2) :
    Cloud.Paired A (3-K.Δ) (Equator.Quiet.Sphere.turn p) (Equator.Quiet.Sphere.factor p) :=
  fun w _ => Cloud.acts_turn A g.tends hν hx w _ (Full.scale w hP h) (Full.special w hP h) p

include hP h in
theorem Full.mapped (τ : ℝ) {s : ℝ} (hs : 0 < s) (x : Point 2) (a : ℝ) :
    Cloud.Paired A (3-K.Δ) (Source.Motion.mapped τ s x a) (Source.Motion.multiplier τ s x a) :=
  fun w _ => Cloud.acts_mapped A g.tends hν hx w _ (Full.scale w hP h) (Full.special w hP h)
    τ hs x a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
