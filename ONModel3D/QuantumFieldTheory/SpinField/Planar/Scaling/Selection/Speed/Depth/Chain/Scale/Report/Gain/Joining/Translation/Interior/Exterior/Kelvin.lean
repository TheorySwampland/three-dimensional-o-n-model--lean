module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed template every scalar component of the volume insertion has inverse sixth-power decay. The bound uses continuity only at its one inverted configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Filter
open QFTInfra.Foundation (Point radius)
open Spherical.Atlas (factorAt)
open Acceleration.Start.Conformal (Rule volumeLeg)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open scoped Classical Topology

variable {q : ℕ} {J : Type} [CommRing J] [Algebra ℝ J]
    [TopologicalSpace J] [ContinuousMul J]
    {K : Cloud (q+1) → J} {χ : ℝ → J} {x : Cloud q}

set_option maxHeartbeats 900000

theorem kelvin (h : Acceleration.Start.Conformal.Rule K (volumeLeg q χ))
    (hc : ∀ z, Function.Injective z → ContinuousAt K z)
    (hx : Function.Injective x) (μ : Module.Dual ℝ J) (hμ : Continuous μ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      |μ (K (Fin.cons y x))| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6 := by
  obtain ⟨t,ht⟩ := (Set.finite_range x).exists_notMem
  let v := fun z : Point 2 => (Fin.cons z (reflected x t) : Cloud (q+1))
  let c := ∏ i, χ (factorAt (x i - t))
  let g := fun z => μ (c * K (v z))
  have hv : Continuous v :=
    continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i
  have h₁ : ContinuousAt (K ∘ v) 0 := (hc (v 0) (shifted_free hx ht)).comp hv.continuousAt
  have h₂ : ContinuousAt (fun z => c * K (v z)) 0 := continuousAt_const.mul h₁
  have hg : ContinuousAt g 0 := hμ.continuousAt.comp h₂
  have hh : ∀ᶠ z in 𝓝 (0 : Point 2), |g z| ≤ |g 0| + 1 :=
    hg.abs.tendsto.eventually_le_const (lt_add_one _)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨R,hR,hfar⟩ := away_from_pole x t hδ
  refine ⟨R,2^6*(|g 0|+1),hR,by positivity,fun y hy => ?_⟩
  obtain ⟨hfree,hne,hinv,hscale⟩ := hfar y hy
  have hp₀ : 0 < QFTInfra.Foundation.radius y := zero_lt_one.trans_le (hR.trans hy)
  have hp : 0 < QFTInfra.Foundation.radius (y-t) := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hne)
  have hm := hsmall (show dist (UniqueCFT.Kelvin.inv (y-t)) 0 < δ by
    rwa [dist_zero_right])
  rw [reflected_value h hx ht hfree hne,map_smul,smul_eq_mul,abs_mul,
    abs_of_pos (pow_pos (inv_pos.mpr hp) _)]
  refine (mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hp).le hscale 6)
    hm (abs_nonneg _) (pow_nonneg (by positivity) _)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
