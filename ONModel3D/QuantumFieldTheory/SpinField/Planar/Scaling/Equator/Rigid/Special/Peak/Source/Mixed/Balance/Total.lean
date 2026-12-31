module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conservation and the far stress estimate force the sum of
the local charges to vanish for each separated tuple. -/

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

include hP A

theorem decay (hz : Function.Injective z) :
    Traction.Flux.Decays (Probe.field K hx v z) := by
  let r := ‖z‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hv (i) : ‖z i‖ < r := (norm_le_pi_norm z i).trans_lt (lt_add_one _)
  have hp : Probe.approaches u t (fun i => sites t i ∘ z) z := sites_limit g.tends z
  obtain ⟨Λ,h⟩ := Probe.outside K v hP hx hp hz hr hv
  obtain ⟨D,c,hD,hc,hd⟩ := h.far
  refine ⟨D,c,hD,hc,?_⟩
  filter_upwards [hd,eventually_gt_atTop (10*r)] with d he hd y hy
  have hi : Function.Injective (Fin.cons y z) := by
    refine Fin.cons_injective_of_injective ?_ hz
    rintro ⟨i,rfl⟩
    linarith only [hy,hv i,hr,hd]
  rw [h.exterior A hP hx hp hi (hd.trans_le hy)]
  exact he y hy

theorem total (hz : Function.Injective z) (hV : Mode V) (he : Radial.Panel.Vanishing V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h : ∀ i, χ =ᶠ[𝓝 (z i)] fun _ => 1) :
    charge (Probe.field K hx v z) V χ = 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds ((he _ (decay K A hx v hP hz)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0,eventually_all.mpr (fun i => eventually_gt_atTop ‖z i‖)]
    with d hd hv
  exact (compare K A hx v hP hz hV hχ hc (fun i => ⟨1,h i⟩) (enlarge_smooth d)
    (enlarge_compact hd) (fun i => (h i).trans (enlarge_one hd (hv i)).symm)).symm

theorem cancel (hz : Function.Injective z) (hV : Mode V) (he : Radial.Panel.Vanishing V) :
    (∑ i, localCharge K hx v z i V) = 0 := by
  have hex (i : Fin m) : ∃ χ, Isolates z i χ := by
    obtain ⟨d,hd⟩ := (isolated_small hz i).exists
    exact ⟨_,hd⟩
  choose f hf using hex
  let b := fun x => ∑ i, f i x
  have hs : ContDiff ℝ ∞ b := ContDiff.sum fun i _ => (hf i).smooth
  have hc : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion
      (fun i => show IsCompact (tsupport (f i)) from (hf i).compact)) fun x hx => ?_
    by_contra hn
    exact hx (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
      (fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)))
  have hb (i : Fin m) : b =ᶠ[𝓝 (z i)] fun _ => 1 := by
    filter_upwards [eventually_all.mpr (fun j => (hf j).value i)] with y hy
    simp only [b, hy, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => local_eq K A hx v hP hz hV (hf i))
    (Eq.trans ?_ (total K A hx v hP hz hV he hs hc hb))
  have hi (i) := integrable_density K hx v hz hV.smooth.continuous
    (hf i).smooth (hf i).compact (hf i).flat
  unfold charge
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hd : fderiv ℝ b x = ∑ i, fderiv ℝ (f i) x :=
    fderiv_fun_sum (A := f) (fun i _ => (hf i).smooth.differentiable (by simp) x)
  simp only [density,hd,_root_.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
