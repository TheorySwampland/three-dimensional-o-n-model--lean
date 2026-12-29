module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! Continue an inversion identity inside the product-one surface.
Radial projection to the surface is analytic on the separated locus
away from the pole. No dilation law for the function is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Filter
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)
open FirstZero.Ball (Away)
open scoped Topology

variable {n : ℕ} {x z : Config 2 n}

def project (x : Config 2 n) : Config 2 n := FirstZero.Ball.weight (-1 / (2 * n)) x • x

theorem Surface.project_eq (h : Surface x) : project x = x := by
  have hw : FirstZero.Ball.weight (-1 / (2 * n)) x = size x ^ (2 * (-1 / (2 * n) : ℝ)) :=
    Real.finsetProd_rpow Finset.univ (fun i => radius (x i)) (fun _ _ => Real.sqrt_nonneg _) _
  rw [project,hw,h.2,Real.one_rpow,one_smul]

theorem project_surface (hn : 0 < n) (hi : Function.Injective x) (hz : Away x) :
    Surface (project x) := by
  let d : ℝ := -1 / (2 * n)
  have hp : 0 < size x := Finset.prod_pos fun i _ => Collision.radius_pos (hz i)
  have hw : FirstZero.Ball.weight d x = size x ^ (2*d) :=
    Real.finsetProd_rpow Finset.univ (fun i => radius (x i)) (fun _ _ => Real.sqrt_nonneg _) _
  have hr : 0 < FirstZero.Ball.weight d x := by rw [hw]; exact Real.rpow_pos_of_pos hp _
  refine ⟨fun _ _ he => hi (smul_right_injective _ hr.ne' he),?_⟩
  have hd : 2*d*(n:ℝ) = -1 := by unfold d; field_simp
  rw [project,dilate hr,hw,← Real.rpow_mul_natCast hp.le,hd,Real.rpow_neg_one,
    inv_mul_cancel₀ hp.ne']

theorem analytic_project (hz : Away x) : AnalyticAt ℝ project x :=
  (FirstZero.Ball.analytic_weight (-1 / (2 * n)) hz).smul analyticAt_id

theorem Surface.continue {F G : Config 2 n → ℝ} (hz : Surface z) (hn : 0 < n)
    (ha : ∀ y, Function.Injective y → AnalyticAt ℝ F y)
    (hb : ∀ y, Function.Injective y → AnalyticAt ℝ G y)
    (he : ∀ᶠ y in 𝓝 z, Surface y → F (positions y) = G y)
    (hx : Surface x) : F (positions x) = G x := by
  let U := {y : Config 2 n | Function.Injective y ∧ Away y}
  have h₁ : AnalyticOnNhd ℝ (F ∘ positions ∘ project) U := by
    intro y hy
    have hs := project_surface hn hy.1 hy.2
    exact (ha _ hs.inverse.1).comp (f := positions ∘ project)
      ((FirstZero.Ball.analytic_positions hs.away).comp (analytic_project hy.2))
  have h₂ : AnalyticOnNhd ℝ (G ∘ project) U := fun y hy =>
    (hb _ (project_surface hn hy.1 hy.2).1).comp (analytic_project hy.2)
  have h₃ : F ∘ positions ∘ project =ᶠ[𝓝 z] G ∘ project := by
    have ht := (analytic_project hz.away).continuousAt.tendsto
    rw [hz.project_eq] at ht
    filter_upwards [ht.eventually he, (UniqueCFT.isOpen_distinct_config n).eventually_mem hz.1,
      Reflect.near hz.away] with y hy hi hw
    exact hy (project_surface hn hi hw)
  have ht := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (FirstZero.Ball.preconnected_away n)
    (show z ∈ U from ⟨hz.1,hz.away⟩) h₃ (show x ∈ U from ⟨hx.1,hx.away⟩)
  simpa only [Function.comp_apply,hx.project_eq] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
end
