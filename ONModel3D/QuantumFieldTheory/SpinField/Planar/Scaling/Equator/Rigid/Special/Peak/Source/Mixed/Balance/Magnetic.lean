module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Fixed

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a magnetic leg the local charge is given by the primary Ward
formula of the exterior observer. The other marks stay in one box. -/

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


open Traction (primaryRate lone)
open Traction.Flux (exists_screen Screen)
open Source.Mixed.Probe (pin single)
local notation "ax" => QFTInfra.CFT.axis (d := 2)

theorem axis_sum (f : Point 2 →L[ℝ] ℝ) (x : Point 2) :
    ∑ i, x i * f (ax i) = f x := by
  have he : (∑ i, x i • ax i) = x := by
    funext j
    simp [Finset.sum_apply,QFTInfra.CFT.axis,Pi.single_apply]
  exact (calc
    _ = f (∑ i, x i • ax i) := by simp [map_sum]
    _ = f x := congrArg f he)

variable {x : Point 2} (l : Fin 2)

include A hP

theorem magnetic (hz : Function.Injective (Fin.cons x z))
    (hV : Mode V) (h : ∀ j, ‖z j‖ < 1) (hx' : 10 < ‖x‖) :
    localCharge K hx (Fin.cons (some l) v) (Fin.cons x z) 0 V =
      fderiv ℝ (A.H _ (Fin.cons (some l) v)) (Fin.cons x z) (Pi.single 0 (V x)) +
        primaryRate K.Δ V x * A.H _ (Fin.cons (some l) v) (Fin.cons x z) := by
  have hi := (Fin.cons_injective_iff.mp hz).2
  have hp : Probe.approaches u t (fun i => sites t i ∘ z) z := sites_limit g.tends z
  obtain ⟨Λ,H⟩ := Probe.outside K v hP hx hp hi one_pos h
  have hf : Free₀ 1 (Fin.cons x (0 : Config 2 0)) := by
    refine ⟨fun i j _ => by omega,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (show (10:ℝ)*1 < ‖x‖ by simpa using hx')
    | succ i => exact i.elim0
  obtain ⟨φ,hφ⟩ := exists_screen hf
  have hfar {y} (hy : y ∈ tsupport φ) : 10*1 < ‖y‖ := (hφ.safe y hy).2 0
  have hh : Isolates (Fin.cons x z) 0 φ := by
    refine ⟨hφ.smooth,hφ.compact,hφ.one,?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      rw [Fin.cons_succ]
      exact notMem_tsupport_iff_eventuallyEq.mp fun h' => by linarith only [hfar h',h j]
  let F (w : Point 2) := A.H _ (Fin.cons (some l) v) (Fin.cons w z)
  let η : Fin 0 → Mark := Fin.elim0
  have he : F =ᶠ[𝓝 x] lone Λ K.Δ K.table η 0 (.inl l) := by
    filter_upwards [hφ.local_move] with w hw
    have hw' := hfar (subset_tsupport _ (by
      change φ w ≠ 0
      rw [hw.one.self_of_nhds]
      exact one_ne_zero))
    exact H.spin A hP hp l (Fin.cons_injective_of_injective (by
      rintro ⟨j,rfl⟩
      linarith only [h j,hw']) hi) hw'
  rw [local_eq K A hx _ hP hz hV hh]
  refine (charge_congr (V := V) fun y hy =>
    H.spin_tensor A hP hx hp l (flat_slope hh.flat hz hy) (hφ.slope hy)).trans ?_
  refine (hφ.field_view H.view η l hV.smooth hV.1).trans ?_
  rw [← prepend_derivative A v (some l) hz, ← he.self_of_nhds, ← axis_sum (fderiv ℝ F x)]
  refine congrArg (· + primaryRate K.Δ V x * F x) (Finset.sum_congr rfl fun j _ =>
    congrArg (V x j * ·) ?_)
  have hd : HasDerivAt (fun t : ℝ => x + t • ax j) (ax j) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (ax j)).const_add x
  have ha : DifferentiableAt ℝ F x :=
    ((A.read _).analytic hz).differentiableAt.comp x (cons_analytic z x).differentiableAt
  have h₀ : x + (0:ℝ) • ax j = x := by simp
  have ht := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  exact (hφ.derivative_view H.view η (.inl l) j).unique
    (ht.congr_of_eventuallyEq (hd.continuousAt.tendsto.eventually (show ∀ᶠ w in 𝓝 (x + (0:ℝ) • ax j), lone Λ K.Δ K.table η 0 (.inl l) w = F w by rw [h₀]; exact he.symm)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
