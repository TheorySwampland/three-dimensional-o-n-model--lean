module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform
import UniqueCFT.Field.AnalyticGeometry
import NonzeroQFT.AngularVolume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Motion
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar test reduces to positions with every other
mark near one distant point. A common fixed plane suffices. -/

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

open Planar.Stress.Fixed.Gap.Tower.Charge (Flat Isolates isolated_small)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
  (density_continuous enlarge_compact enlarge_smooth enlarge_slope enlarge_one)
open Planar.Stress.Fixed.Gap.Visitor.Global (scaled)
variable {ψ : Point 2 → ℝ} {i : Fin m} (hP : g.Q ∈ primaryLaws ν g.F g.p)

open Planar.Stress.Fixed.Gap.Visitor (analytic_integral_compact)
open Planar.Stress.Fixed.Gap.Compact.Active (join_analytic)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Planar.Current.Lattice.Identify (free_preconnected free_injective)

variable {a : Symbol} {J : Config 2 m → ℝ} {c : Point 2}

def Holds (V : Point 2 → Point 2) (J : Config 2 m → ℝ) (z : Config 2 m) : Prop :=
  ∀ᶠ d : ℝ in 𝓝[>] 0,
    charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) V (enlarge d) = J z

include A hP in
theorem continue_head (hV : Mode V) (hJ : AnalyticOnNhd ℝ J (slice m))
    (hr : 0 < r) (hc : r ≤ ‖c‖)
    (h : ∀ z ∈ slice m, (∀ i, ‖z i - c‖ < r) → Holds K hx v V J z)
    {q : Config 2 m} (hq : q ∈ slice m) :
    Holds K hx v V J q := by
  let F (z : Config 2 m) := localCharge K hx (Fin.cons none v) (Fin.cons 0 z) 0 V
  have hf : AnalyticOnNhd ℝ F (slice m) := fun z hz =>
    (analytic K A hx (Fin.cons none v) hP hz hV 0).comp
      (f := fun y : Config 2 m => (Fin.cons 0 y : Config 2 (m+1))) (analytic_prepend z 0)
  obtain ⟨z,hz,hc'⟩ := slice_enter (m := m) hr hc
  have hp : ∀ᶠ z' in 𝓝 z, ∀ i, ‖z' i - c‖ < r :=
    eventually_all.mpr fun i =>
      ((((continuous_apply i).sub continuous_const).norm).tendsto z).eventually_lt_const (hc' i)
  have he : F =ᶠ[𝓝 z] J := by
    filter_upwards [hp,(slice_open m).eventually_mem hz] with y hy hy'
    obtain ⟨d,hd,hd'⟩ := ((isolate_head hy').and (h y hy' hy)).exists
    exact (local_eq K A hx _ hP hy' hV hd).trans hd'
  have hu := hf.eqOn_of_preconnected_of_eventuallyEq hJ (slice_preconnected m) hz he hq
  filter_upwards [isolate_head hq] with d hd
  exact (local_eq K A hx _ hP hq hV hd).symm.trans hu

theorem head_value :
    AnalyticOnNhd ℝ (fun z => A.H _ (Fin.cons a v) (Fin.cons 0 z)) (slice m) :=
  fun z hz => ((A.read _).analytic hz).comp
    (f := fun y : Config 2 m => (Fin.cons 0 y : Config 2 (m+1))) (analytic_prepend z 0)

theorem prepend_derivative (a : Symbol) {x : Point 2}
    (hz : Function.Injective (Fin.cons x z)) (w : Point 2) :
    fderiv ℝ (fun y => A.H _ (Fin.cons a v) (Fin.cons y z)) x w =
      fderiv ℝ (A.H _ (Fin.cons a v)) (Fin.cons x z) (Pi.single 0 w) := by
  let L : Point 2 →L[ℝ] Config 2 (m+1) := ContinuousLinearMap.single ℝ (fun _ : Fin (m+1) => Point 2) 0
  have he : (fun y => (Fin.cons y z : Config 2 (m+1))) =
      fun y => L y + Fin.cons 0 z := by
    funext y j
    cases j using Fin.cases with
    | zero => simp [L]
    | succ i => simp [L]
  have hl : HasFDerivAt (fun y => (Fin.cons y z : Config 2 (m+1))) L x := by
    rw [he]
    exact L.hasFDerivAt.add_const _
  exact congrArg (fun M : Point 2 →L[ℝ] ℝ => M w)
    ((((A.read (Fin.cons a v)).analytic hz).differentiableAt.hasFDerivAt.comp x hl).fderiv)

theorem head_derivative (a : Symbol) (w : Point 2) :
    AnalyticOnNhd ℝ (fun z => fderiv ℝ (fun y => A.H _ (Fin.cons a v) (Fin.cons y z)) 0 w)
      (slice m) := by
  intro z hz
  have hh := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 w : Config 2 (m+1))).analyticAt _).comp
    ((A.read (Fin.cons a v)).analytic hz).fderiv
  apply (hh.comp (f := fun y : Config 2 m => (Fin.cons 0 y : Config 2 (m+1)))
    (analytic_prepend z 0)).congr
  filter_upwards [(slice_open m).eventually_mem hz] with y hy
  exact (prepend_derivative A v a hy w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
