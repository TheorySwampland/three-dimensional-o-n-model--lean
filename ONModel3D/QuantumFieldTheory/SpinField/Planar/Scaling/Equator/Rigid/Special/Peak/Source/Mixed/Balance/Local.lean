module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The contour about one mark is independent of the cutoff.
Use its value to define the charge even when the separation shrinks. -/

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

theorem flat_slope (h : Flat z χ) (hz : Function.Injective z)
    {y : Point 2} (hy : y ∈ tsupport (fderiv ℝ χ)) :
    Function.Injective (Fin.cons y z) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hz⟩
  rintro ⟨j,rfl⟩
  obtain ⟨c,hc⟩ := h j
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  filter_upwards [hc.eventually_nhds] with x hh
  rw [Filter.EventuallyEq.fderiv_eq hh,fderiv_const_apply,Pi.zero_apply]

theorem integrable_density (hz : Function.Injective z) (hV : Continuous V) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (h : Flat z χ) :
    Integrable (density (Probe.field K hx v z) V χ) := by
  refine (density_continuous hχ hV fun y hy => ?_).integrable_of_hasCompactSupport ?_
  · refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact ((Probe.reads K hx v i j).analytic (flat_slope h hz hy)).continuousAt.comp (f := fun x => (Fin.cons x z : Config 2 (m+1)))
      (cons_analytic z y).continuousAt
  exact (hc.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _)

include hP A

theorem compare (hz : Function.Injective z) (hV : Mode V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h : Flat z χ)
    (hψ : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ) (he : ∀ i, χ =ᶠ[𝓝 (z i)] ψ) :
    charge (Probe.field K hx v z) V χ = charge (Probe.field K hx v z) V ψ := by
  have h' : Flat z ψ := by
    intro j
    obtain ⟨c,hc⟩ := h j
    exact ⟨c,(he j).symm.trans hc⟩
  have hn : ∀ i, z i ∉ tsupport (χ-ψ) := by
    intro j
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he j] with y hy
    rw [Pi.sub_apply,hy,sub_self,Pi.zero_apply]
  apply sub_eq_zero.mp
  rw [charge,charge,← integral_sub (integrable_density K hx v hz hV.smooth.continuous hχ hc h)
    (integrable_density K hx v hz hV.smooth.continuous hψ hp h')]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (conserved K A hx v hP hz hV (hχ.sub hψ) (hc.sub hp) hn)
  simp only [density,fderiv_fun_sub (hχ.differentiable (by simp) y) (hψ.differentiable (by simp) y),_root_.sub_apply,sub_mul,Finset.sum_sub_distrib]

def localCharge (z : Config 2 m) (i : Fin m) (V : Point 2 → Point 2) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) fun d =>
    charge (Probe.field K hx v z) V (Planar.Stress.Fixed.Gap.Visitor.Global.scaled (z i) d)

theorem local_eq (hz : Function.Injective z) (hV : Mode V) (h : Isolates z i χ) :
    localCharge K hx v z i V = charge (Probe.field K hx v z) V χ := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [isolated_small hz i] with d hd
  exact compare K A hx v hP hz hV h.smooth h.compact h.flat hd.smooth hd.compact (h.agree hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
