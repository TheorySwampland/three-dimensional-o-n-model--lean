module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer
import UniqueCFT.Field.AnalyticGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Analytic velocities and primary weights of the two motions.
Translations and rotations are also used at the centered scalar. -/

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
open Stress.Fixed (Observable IsBoundedObservable)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (beyond Mark Free₀ tensorAt)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge_zero_view density_support Decays)
open Selection.Network.Eliminate.Origin.Cap

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} (K : Column g) (A : Table u ν t X) (hx : Scalar u t X)
    (v : Fin m → Symbol) {r : ℝ}

open Planar.Stress.Fixed.Gap.Tower.Charge (Flat Isolates isolated_small)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
  (density_continuous enlarge_compact enlarge_smooth enlarge_slope enlarge_one)
open Planar.Stress.Fixed.Gap.Visitor.Global (scaled)
variable {ψ : Point 2 → ℝ} {i : Fin m} (hP : g.Q ∈ primaryLaws ν g.F g.p)


open Peak.Wall (terminal)
open Stress.Fixed.Construction.Response (mesh)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {y x : Point 2}

open Planar.Stress.WardFlux (specialField specialFrame jac_special jac_id jac)
open Traction (primaryRate)
local notation "ax" => QFTInfra.CFT.axis (d := 2)
local notation "jet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

theorem mode_constant (x : Point 2) : Mode (fun _ => x) :=
  ⟨Killing.constant x,fun _ => analyticAt_const⟩

theorem mode_id : Mode id := ⟨Killing.dilation,fun _ => analyticAt_id⟩

private theorem projection (x : Point 2) (i : Fin 3) :
    AnalyticAt ℝ (fun y : Point 2 => y i) x :=
  (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).analyticAt _

theorem mode_special : Mode jet := by
  have he : jet = fun y => specialField y 2 := by
    funext y
    simp [Thermal.Exclusion.Delete.Exterior.Shell.velocity]
  rw [he]
  refine ⟨Killing.special _,fun x => ?_⟩
  have hs : AnalyticAt ℝ (fun y : Point 2 => QFTInfra.Foundation.radius y ^ 2) x := by
    simp only [Planar.Stress.Geometry.radius_sq,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun i _ => (projection x i).mul (projection x i)
  exact (((analyticAt_const (v := (2:ℝ))).mul (projection x 2)).smul analyticAt_id).sub
    (hs.smul (analyticAt_const (v := ax 2)))

theorem mode_angular (i j : Fin 3) : Mode (Probe.angular i j) := by
  refine ⟨?_,fun x => ((projection x i).smul (analyticAt_const (v := ax j))).sub
    ((projection x j).smul (analyticAt_const (v := ax i)))⟩
  intro x
  have he (a b) :
      jac (Probe.angular i j) x a b = (ax b i) * ax j a - (ax b j) * ax i a := by
    unfold jac
    have hd := ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul_const (ax j a)).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) j x).mul_const (ax i a))
    change fderiv ℝ ((fun y : Point 2 => y i * ax j a) - (fun y => y j * ax i a)) x (ax b) = _
    rw [hd.fderiv]
    simp [mul_comm]
  refine ⟨0,fun a b => ?_⟩
  simp only [ite_self,he]
  have hf (i j) : ax i j = ax j i := by simp [QFTInfra.CFT.axis,Pi.single_apply,eq_comm]
  rw [hf b i,hf b j,hf a i,hf a j]
  ring

theorem rate_id (Δ : ℝ) (x : Point 2) :
    primaryRate Δ id x = Δ := by
  simp [primaryRate,jac_id]

theorem rate_special (Δ : ℝ) (x : Point 2) :
    primaryRate Δ jet x = Δ * (2*x 2) := by
  have he : jet = fun y => specialField y 2 := by
    funext y
    simp [Thermal.Exclusion.Delete.Exterior.Shell.velocity]
  rw [he]
  simp [primaryRate,jac_special,specialFrame,Matrix.vecMulVec_apply,mul_comm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
