module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Analytic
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

/-! An identity about the first mark extends from any nonempty
open set of positions, including the slice with that mark at zero. -/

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

def slice (m : ℕ) := {z : Config 2 m | Function.Injective (Fin.cons (0 : Point 2) z)}

theorem enter {D : Set (Config 2 m)} (ho : IsOpen D) (hd : D.Nonempty) :
    ∃ z ∈ D, Function.Injective z :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume hd).ne' (ae_restrict_of_ae (ae_injective_config m))

theorem slice_preconnected (m : ℕ) : IsPreconnected (slice m) := by
  have he : slice m = {y : Config 2 m | Planar.Current.Lattice.Unique.Free 0 y} := by
    ext y
    exact ⟨fun h => ⟨(Fin.cons_injective_iff.mp h).2,fun j hj =>
      (Fin.cons_injective_iff.mp h).1 ⟨j,hj⟩⟩,fun h => free_injective h⟩
  rw [he]
  exact free_preconnected _

theorem analytic_prepend (z : Config 2 m) (p : Point 2) :
    AnalyticAt ℝ (fun y : Config 2 m => (Fin.cons p y : Config 2 (m+1))) z :=
  (join_analytic (p,z)).comp (f := fun y => (p,y)) (analyticAt_const.prod analyticAt_id)

theorem slice_open (m : ℕ) : IsOpen (slice m) :=
  (UniqueCFT.isOpen_distinct_config _).preimage (continuous_iff_continuousAt.mpr
    (fun z => (analytic_prepend z 0).continuousAt))

theorem slice_enter {c : Point 2} (hr : 0 < r) (hc : r ≤ ‖c‖) :
    ∃ z ∈ slice m, ∀ i, ‖z i - c‖ < r := by
  let D := {y : Config 2 m | ∀ i, ‖y i - c‖ < r}
  have ho : IsOpen D := by
    simp only [D,ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).sub continuous_const).norm) continuous_const
  obtain ⟨z,hz,hi⟩ := enter ho ⟨fun _ => c,fun i => by simpa using hr⟩
  refine ⟨z,Fin.cons_injective_iff.mpr ⟨?_,hi⟩,hz⟩
  rintro ⟨i,hi⟩
  have h := hz i
  rw [hi,zero_sub,norm_neg] at h
  exact h.not_ge hc

theorem isolate_head (hz : z ∈ slice m) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Isolates (Fin.cons 0 z) 0 (enlarge d) := by
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i, d*2 < ‖z i‖ := by
    refine eventually_all.mpr fun i => ?_
    have h : z i ≠ 0 := fun he => (Fin.cons_injective_iff.mp hz).1 ⟨i,he⟩
    have ht : Tendsto (fun d : ℝ => d*2) (𝓝[>] 0) (𝓝 (0*2)) :=
      (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const _
    exact ht.eventually_lt_const (by rw [zero_mul]; exact norm_pos_iff.mpr h)
  filter_upwards [hs,self_mem_nhdsWithin] with d hd hd'
  have hp : 0 < d := hd'
  refine ⟨enlarge_smooth _,enlarge_compact hp,enlarge_one hp (by simpa using hp),?_⟩
  intro j hj
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ i =>
    rw [Fin.cons_succ]
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hd i))] with y hy
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hy.not_ge (by simpa only [mul_comm] using
      Radial.Forecast.Experiment.enlarge_bound hp h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
