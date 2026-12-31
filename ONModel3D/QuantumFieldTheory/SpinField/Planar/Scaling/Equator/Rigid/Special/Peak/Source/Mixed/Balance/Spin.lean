module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Center
import NonzeroQFT.AngularVolume

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Modes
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

/-! Continue the magnetic Ward identity from one exterior
magnetic insertion to every separated configuration. -/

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

theorem spin_patch (m : ℕ) :
    ∃ q : Config 2 (m+1), Function.Injective q ∧
      ∀ᶠ z in 𝓝 q, Function.Injective z ∧ 10 < ‖z 0‖ ∧ ∀ i : Fin m, ‖z i.succ‖ < 1 := by
  let S := {z : Config 2 (m+1) | 10 < ‖z 0‖ ∧ ∀ i : Fin m, ‖z i.succ‖ < 1}
  have ho : IsOpen S := by
    simp only [S,ofPred_and,ofPred_forall]
    exact (isOpen_lt continuous_const (continuous_apply _).norm).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply _).norm continuous_const)
  have hs : S.Nonempty := by
    refine ⟨Fin.cons (Pi.single 2 11) 0,?_,fun j => ?_⟩
    · norm_num [Pi.norm_single]
    · simp
  obtain ⟨q,hq,hi⟩ := enter ho hs
  exact ⟨q,hi,((UniqueCFT.isOpen_distinct_config _).eventually_mem hi).and (ho.eventually_mem hq)⟩

include hP in
theorem spin (l : Fin 2) (hV : Mode V) {d : Point 2 → ℝ}
    (hd : ∀ x, AnalyticAt ℝ d x) (hr : ∀ x, primaryRate K.Δ V x = d x) :
    HeadLaw K hx A (some l) v V d := by
  let w := (Fin.cons (some l) v : Fin (m+1) → Symbol)
  let S := {q : Config 2 (m+1) | Function.Injective q}
  let f (q : Config 2 (m+1)) := localCharge K hx w q 0 V
  let F := A.H _ w
  let G (q : Config 2 (m+1)) := fderiv ℝ F q (Pi.single 0 (V (q 0))) + d (q 0) * F q
  have hf : AnalyticOnNhd ℝ f S := fun _ h => analytic K A hx w hP h hV _
  have hg : AnalyticOnNhd ℝ G S := by
    intro q h
    have ha : AnalyticAt ℝ F q := (A.read w).analytic h
    have he := (ContinuousLinearMap.proj 0 : Config 2 (m+1) →L[ℝ] Point 2).analyticAt q
    have hw := ((ContinuousLinearMap.single ℝ (fun _ : Fin (m+1) => Point 2) 0).analyticAt _).comp
      ((hV.2 _).comp he)
    exact (((ContinuousLinearMap.id ℝ (Config 2 (m+1) →L[ℝ] ℝ)).analyticAt_bilinear _).comp (ha.fderiv.prod hw)).add (((hd _).comp he).mul ha)
  obtain ⟨q,hq,h⟩ := spin_patch m
  have he : f =ᶠ[𝓝 q] G := by
    filter_upwards [h] with y hy
    have hi : Function.Injective (Fin.cons (y 0) (Fin.tail y)) := by
      rw [Fin.cons_self_tail]
      exact hy.1
    have hh := magnetic K A hx v hP l hi hV hy.2.2 hy.2.1
    rw [Fin.cons_self_tail,hr] at hh
    exact hh
  intro x z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (UniqueCFT.isPreconnected_distinct_config _)
    hq he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
