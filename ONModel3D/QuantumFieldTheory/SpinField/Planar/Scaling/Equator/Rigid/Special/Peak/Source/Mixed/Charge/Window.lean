module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Enlarge
import Mathlib.Tactic.Linarith

/-! Cutoffs separating the first scalar insertion from the other marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

structure Window (z : Config 2 m) (χ : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  one : χ =ᶠ[𝓝 0] fun _ => 1
  away : ∀ i, χ =ᶠ[𝓝 (z i)] fun _ => 0

variable {z : Config 2 m} {χ ψ : Point 2 → ℝ}

theorem small_window (hz : Function.Injective (Fin.cons 0 z)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Window z (enlarge r) := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r*2 < ‖z i‖ := by
    refine eventually_all.mpr fun i => ?_
    have h : z i ≠ 0 := fun he => (Fin.cons_injective_iff.mp hz).1 ⟨i,he⟩
    have ht : Tendsto (fun r : ℝ => r*2) (𝓝[>] 0) (𝓝 (0*2)) :=
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const _
    exact ht.eventually (gt_mem_nhds (by rw [zero_mul]; exact norm_pos_iff.mpr h))
  filter_upwards [hs,self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  refine ⟨enlarge_smooth _,enlarge_compact hp,enlarge_one hp (by simpa using hp),fun i => ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hr i))] with y hy
  refine image_eq_zero_of_notMem_tsupport (f := ⇑disc) ?_
  rw [disc.tsupport_eq,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  exact not_le.mpr hy

theorem Window.difference (h : Window z χ) (h' : Window z ψ) :
    ∀ i, Fin.cons (α := fun _ : Fin (m+1) => Point 2) 0 z i ∉ tsupport (χ-ψ) := by
  intro i
  apply notMem_tsupport_iff_eventuallyEq.mpr
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    filter_upwards [h.one,h'.one] with x hx hx'
    rw [Pi.sub_apply,hx,hx',sub_self,Pi.zero_apply]
  | succ i =>
    simp only [Fin.cons_succ]
    filter_upwards [h.away i,h'.away i] with x hx hx'
    rw [Pi.sub_apply,hx,hx',sub_self,Pi.zero_apply]

theorem Window.slope (h : Window z χ) (hz : Function.Injective (Fin.cons 0 z))
    {y : Point 2} (hy : y ∈ tsupport (fderiv ℝ χ)) :
    Function.Injective (Fin.cons y (Fin.cons 0 z)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hz⟩
  rintro ⟨i,rfl⟩
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    filter_upwards [h.one.eventually_nhds] with u hu
    rw [Filter.EventuallyEq.fderiv_eq hu,fderiv_const_apply,Pi.zero_apply]
  | succ i =>
    simp only [Fin.cons_succ]
    filter_upwards [(h.away i).eventually_nhds] with u hu
    rw [Filter.EventuallyEq.fderiv_eq hu,fderiv_const_apply,Pi.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
