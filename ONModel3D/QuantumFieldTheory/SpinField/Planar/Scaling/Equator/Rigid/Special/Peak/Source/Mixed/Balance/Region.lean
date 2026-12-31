module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Screen
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continue conservation in the stress position from the exterior
of one packet through the complement of the marked points. -/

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

def Mode (V : Point 2 → Point 2) : Prop :=
  Killing V ∧ ∀ x, AnalyticAt ℝ V x

theorem Mode.smooth (h : Mode V) : ContDiff ℝ ∞ V :=
  contDiff_iff_contDiffAt.mpr fun x => (h.2 x).contDiffAt

theorem cons_analytic (z : Config 2 m) (y : Point 2) :
    AnalyticAt ℝ (fun x => (Fin.cons x z : Config 2 (m+1))) y := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact analyticAt_id
  | succ j =>
    simp only [Fin.cons_succ]
    exact analyticAt_const

theorem regular_field (hz : Function.Injective z) (hV : Mode V) :
    Regular (Probe.field K hx v z) V (range z)ᶜ := by
  intro i x h
  unfold row
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (analyticAt_pi_iff.mp (hV.2 x) j).mul
    (((Probe.reads K hx v i j).analytic (Fin.cons_injective_of_injective h hz)).comp (f := fun y => (Fin.cons y z : Config 2 (m+1)))
      (cons_analytic z x))

theorem charge_congr {S : Point 2 → Tensor}
    (h : ∀ x ∈ tsupport (fderiv ℝ χ), T x = S x) : charge T V χ = charge S V χ := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (fderiv ℝ χ)
  · simp only [density,h x hx]
  simp [density,image_eq_zero_of_notMem_tsupport hx]

theorem extend (h : Regular T V (range z)ᶜ) (hr : 0 < r) (hz : ∀ i, ‖z i‖ < r)
    (he : ∀ χ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ beyond r → charge T V χ = 0) :
    EqOn (divergence T V) (fun _ => 0) (range z)ᶜ := by
  have ho : IsOpen (beyond r) := isOpen_lt continuous_const continuous_norm
  have hs : beyond r ⊆ (range z)ᶜ := by
    rintro _ h₁ ⟨i,rfl⟩
    change 10*r < ‖z i‖ at h₁
    linarith only [h₁,hz i,hr]
  have hd := weak ho (T := T) (V := V) (fun i _ hh => h i _ (hs hh)) he
  have hm : 1 < Module.rank ℝ (Point 2) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Point])
  have hp := ((Set.finite_range z).countable.isConnected_compl_of_one_lt_rank hm).isPreconnected
  let y : Point 2 := Pi.single (2:Fin 3) (11*r)
  have hy : y ∈ beyond r := by
    change 10*r < ‖y‖
    rw [show ‖y‖ = 11*r by simp [y,Pi.norm_single,abs_of_pos hr]]
    linarith only [hr]
  exact h.div.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    hp (hs hy) ((ho.eventually_mem hy).mono fun _ hx => hd hx)

variable (hP : g.Q ∈ primaryLaws ν g.F g.p)

include hP A in
theorem conserved (hz : Function.Injective z) (hV : Mode V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : ∀ i, z i ∉ tsupport χ) :
    charge (Probe.field K hx v z) V χ = 0 := by
  let r := ‖z‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hv (i) : ‖z i‖ < r := (norm_le_pi_norm z i).trans_lt (lt_add_one _)
  obtain ⟨Λ,h⟩ := Probe.outside K v hP hx (show Probe.approaches u t (fun i => sites t i ∘ z) z from sites_limit g.tends z) hz hr hv
  have he {y} (hy : y ∈ beyond r) : Function.Injective (Fin.cons y z) := by
    refine Fin.cons_injective_of_injective ?_ hz
    rintro ⟨i,rfl⟩
    change 10*r < ‖z i‖ at hy
    linarith only [hy,hv i,hr]
  have h₀ := regular_field K hx v hz hV
  refine strong h₀ (extend h₀ hr hv ?_) hχ hc ?_
  · intro ψ hψ hp hsub
    refine (charge_congr fun y hy => h.exterior A hP hx (show Probe.approaches u t (fun i => sites t i ∘ z) z from sites_limit g.tends z)
      (he (hsub (tsupport_fderiv_subset ℝ hy))) (hsub (tsupport_fderiv_subset ℝ hy))).trans ?_
    apply charge_zero_view h.view _ hV.smooth hV.1 hψ hp
    intro y hy
    exact ⟨fun i j _ => by omega,fun i => by
      cases i using Fin.cases with
      | zero => exact hsub hy
      | succ i => exact i.elim0⟩
  · rintro _ hq ⟨i,rfl⟩
    exact hs i hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
