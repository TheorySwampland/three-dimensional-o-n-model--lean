module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hold the cutoff fixed as all marks move in a small neighborhood.
The compact integral is analytic in all positions together. -/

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

theorem valid_near (h : Isolates z i χ) : ∀ᶠ q in 𝓝 z, Isolates q i χ := by
  have hv : ∀ᶠ q in 𝓝 z, ∀ j, χ =ᶠ[𝓝 (q j)] fun _ => if j = i then 1 else 0 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (h.value j).eventually_nhds
  filter_upwards [hv] with q hq
  exact ⟨h.smooth,h.compact,by simpa using hq i,fun j hj => by simpa [hj] using hq j⟩

theorem analytic_fixed (hz : Function.Injective z) (hV : Continuous V) (h : Isolates z i χ) :
    AnalyticAt ℝ (fun q => charge (Probe.field K hx v q) V χ) z := by
  let S := tsupport (fderiv ℝ χ)
  have hs : IsCompact S := (h.compact.fderiv ℝ).isCompact
  let w (k : Fin 3 × Fin 3) (y : Point 2) := fderiv ℝ χ y (QFTInfra.CFT.axis k.1) * V y k.2
  have hw (k) : Continuous (w k) :=
    ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((continuous_apply k.2).comp hV)
  let F (k : Fin 3 × Fin 3) (a : Config 2 m × Point 2) := Probe.field K hx v a.1 a.2 k.1 k.2
  have ha (k : Fin 3 × Fin 3) (y) (hy : y ∈ S) : AnalyticAt ℝ (F k) (z,y) := by
    have he : AnalyticAt ℝ (fun a : Config 2 m × Point 2 => (a.2,a.1)) (z,y) :=
      ((ContinuousLinearMap.snd ℝ (Config 2 m) (Point 2)).analyticAt _).prod
        ((ContinuousLinearMap.fst ℝ (Config 2 m) (Point 2)).analyticAt _)
    exact ((Probe.reads K hx v k.1 k.2).analytic (flat_slope h.flat hz hy)).comp
      (f := fun a : Config 2 m × Point 2 => (Fin.cons a.2 a.1 : Config 2 (m+1))) (x := (z,y))
      ((join_analytic (y,z)).comp (f := fun a : Config 2 m × Point 2 => (a.2,a.1)) (x := (z,y)) he)
  have hf := Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun k _ => analytic_integral_compact (μ := volume) hs (ha k) (hw k))
  apply hf.congr
  filter_upwards [valid_near h, (UniqueCFT.isOpen_distinct_config _).eventually_mem hz] with q hq hi
  unfold charge
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (μ := volume)
    (f := density (Probe.field K hx v q) V χ) (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun he => hx (density_support _ _ _ he)))]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hs.measurableSet fun x _ => ?_
    simp only [Fintype.sum_prod_type,w,F,density]
  intro k _
  apply ContinuousOn.integrableOn_compact hs
  refine (hw k).continuousOn.mul ?_
  intro y hy
  exact (((Probe.reads K hx v k.1 k.2).analytic (flat_slope hq.flat hi hy)).continuousAt.comp (f := fun x => (Fin.cons x q : Config 2 (m+1)))
    (cons_analytic q y).continuousAt).continuousWithinAt

include hP A in
theorem analytic (hz : Function.Injective z) (hV : Mode V) (i : Fin m) :
    AnalyticAt ℝ (fun q => localCharge K hx v q i V) z := by
  obtain ⟨_,h⟩ := (isolated_small hz i).exists
  apply (analytic_fixed K hx v hz hV.smooth.continuous h).congr
  filter_upwards [valid_near h,(UniqueCFT.isOpen_distinct_config _).eventually_mem hz] with q hq hi
  exact (local_eq K A hx v hP hi hV hq).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
