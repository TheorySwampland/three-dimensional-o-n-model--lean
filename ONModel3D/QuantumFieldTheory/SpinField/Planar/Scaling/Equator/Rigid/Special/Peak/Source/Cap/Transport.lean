module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Uniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence with a moving nonnegative majorant of
constant total mass. Apply ordinary dominated convergence to the two
nonnegative pieces after truncating each by the limiting majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace Y] {μ : Measure Y} {z : X} {f g : X → Y → ℝ}

private theorem below {B : Y → ℝ} (hB : Measurable B) (hi : Integrable B μ)
    (hf : ∀ x, Measurable (f x)) (h₀ : ∀ᶠ x in 𝓝 z, ∀ y, 0 ≤ f x y)
    (hb : ∀ y, f z y ≤ B y)
    (hl : ∀ᵐ y ∂μ, ContinuousAt (fun x => f x y) z) :
    Tendsto (fun x => ∫ y, min (f x y) (B y) ∂μ) (𝓝 z) (𝓝 (∫ y, f z y ∂μ)) ∧
      ∀ᶠ x in 𝓝 z, Integrable (fun y => min (f x y) (B y)) μ := by
  have hm (x : X) := ((hf x).min hB).aestronglyMeasurable (μ := μ)
  have hr : ∀ᶠ x in 𝓝 z, ∀ᵐ y ∂μ, ‖min (f x y) (B y)‖ ≤ B y := by
    filter_upwards [h₀] with x hx
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (le_min (hx y) ((h₀.self_of_nhds y).trans (hb y)))]
    exact min_le_right _ _
  refine ⟨tendsto_integral_filter_of_dominated_convergence B (.of_forall hm) hr hi ?_,
    hr.mono fun x hx => hi.mono' (hm x) hx⟩
  filter_upwards [hl] with y hy
  simpa only [min_eq_left (hb y)] using hy.tendsto.min (tendsto_const_nhds (x := B y))

theorem transport_tendsto
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x))
    (hi : ∀ x, Integrable (g x) μ)
    (he : ∀ x, (∫ y, g x y ∂μ) = ∫ y, g z y ∂μ)
    (hb : ∀ᶠ x in 𝓝 z, ∀ y, f x y ∈ Icc (0 : ℝ) (g x y))
    (hl : ∀ᵐ y ∂μ, ContinuousAt (fun x => f x y) z)
    (hk : ∀ᵐ y ∂μ, ContinuousAt (fun x => g x y) z) :
    ContinuousAt (fun x => ∫ y, f x y ∂μ) z := by
  have hfi : ∀ᶠ x in 𝓝 z, Integrable (f x) μ := by
    filter_upwards [hb] with x hx
    refine (hi x).mono' (hf x).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hx y).1]
    exact (hx y).2
  obtain ⟨l, li⟩ := below (hg z) (hi z) hf
    (hb.mono fun x hx y => (hx y).1) (fun y => (hb.self_of_nhds y).2) hl
  obtain ⟨r, ri⟩ := below (f := fun x y => g x y - f x y) (hg z) (hi z)
    (fun x => (hg x).sub (hf x)) (hb.mono fun x hx y => sub_nonneg.mpr (hx y).2)
    (fun y => sub_le_self _ (hb.self_of_nhds y).1)
    (by filter_upwards [hl, hk] with y hy hy'; exact hy'.sub hy)
  have u := (tendsto_const_nhds (x := ∫ y, g z y ∂μ)).sub r
  rw [integral_sub (hi z) hfi.self_of_nhds, sub_sub_cancel] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [li, hfi] with x hx hi'
    exact integral_mono hx hi' fun _ => min_le_left _ _
  · filter_upwards [ri, hfi] with x hx hi'
    have hr := integral_mono hx ((hi x).sub' hi') fun _ => min_le_left _ _
    rw [integral_sub (hi x) hi', he] at hr
    exact le_sub_comm.mp hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
