module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Trace
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Three inverse powers with a bounded analytic remainder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open Gap.Free.Multipole (Poly)

variable {f g : ℝ → ℝ} {A B C Δ : ℝ}

theorem regular_part (hg : AnalyticAt ℝ g 0) :
    ∃ (a b c : ℝ) (r : ℝ → ℝ), AnalyticAt ℝ r 0 ∧
      ∀ t : ℝ, g t = a + b*t + c*t^2 + r t*t^3 := by
  let u := dslope g 0
  let v := dslope u 0
  let w := dslope v 0
  refine ⟨g 0,u 0,v 0,w,((hg.dslope 0).dslope 0).dslope 0,?_⟩
  intro t
  have he (g : ℝ → ℝ) : g t = g 0 + t * dslope g 0 t := by
    have hs := sub_smul_dslope g 0 t
    rw [sub_zero,smul_eq_mul] at hs
    rw [hs,add_sub_cancel]
  calc
    g t = g 0 + t * u t := he g
    _ = g 0 + t * (u 0 + t * v t) := by rw [he u]
    _ = g 0 + t * (u 0 + t * (v 0 + t * w t)) := by rw [he v]
    _ = _ := by ring

theorem laurent (hg : AnalyticAt ℝ g 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - g t / t^3| ≤ C) :
    ∃ a b c L : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |f t - (a/t^3 + b/t^2 + c/t)| ≤ L := by
  obtain ⟨a,b,c,r,hr,he⟩ := regular_part hg
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), |r t| < |r 0|+1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (hr.continuousAt.abs.eventually (gt_mem_nhds (by linarith)))
  refine ⟨a,b,c,C + (|r 0|+1),?_⟩
  filter_upwards [h,hu,self_mem_nhdsWithin] with t ht hr' hp
  have h₀ : 0 < t := hp
  have eq : f t - (a/t^3 + b/t^2 + c/t) = f t - g t / t^3 + r t := by
    rw [he]
    field_simp
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add ht hr'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
