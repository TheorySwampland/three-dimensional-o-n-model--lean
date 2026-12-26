module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Result

/-! The integrated gain of the conditional mean is bounded by the first
moment of the ordered displacement, divided by the total squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory Set
open Transport (IsPlan)
open Split (avg)
open Slope (mean)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {π : Measure ((V → ℝ) × (V → ℝ))}

theorem floor (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) (i : V) :
    1 / 2 ≤ ∫ x, mean G.d G.M x i ∂G.μ := by
  have := G.left.prob G.box
  let f := fun x => mean G.d G.M x i
  have hf : Continuous f := Slope.base_mean_cont _ _ _ _ _
  have h1 : avg G.d G.Q f ≤ avg G.d G.P f := by
    rw [avg, avg, ← hπ.integral_snd hf.aestronglyMeasurable,
      ← hπ.integral_fst hf.aestronglyMeasurable]
    refine integral_mono_ae (hπ.integrable_snd (G.right.integrable G.box hf.continuousOn))
      (hπ.integrable_fst (G.integrable hf)) ?_
    filter_upwards [hπ.ae_fst (G.left.ae_mem G.box), hπ.ae_snd (G.right.ae_mem G.box), ho]
      with z hx hy hxy
    exact Slope.plain_mono G.net G.box hx hy hxy i
  have h2 : avg G.d G.Q f = 1 - avg G.d G.P f := by
    refine (G.left.avg_flip G.box hf).trans ?_
    rw [← G.left.const G.box 1, ← G.left.sub (U := fun _ => 1) G.box continuousOn_const hf.continuousOn]
    exact integral_congr_ae ((G.left.ae_mem G.box).mono fun x hx => G.mean_complement hx i)
  change 1 / 2 ≤ avg G.d G.P f
  linarith only [h1,h2]

theorem bias_mean (i : V) :
    (∫ x, G.bias x i ∂G.μ) =
      (∫ x, x i ∂G.μ) / G.d i - ∫ x, mean G.d G.M x i ∂G.μ := by
  have hp : Continuous (fun x => mean G.d G.P x i) := Slope.plus_mean_cont G.net.strength _ _ _
  have hm : Continuous (fun x => mean G.d G.M x i) := Slope.base_mean_cont _ _ _ _ _
  rw [← G.conditional_mean, ← integral_sub (G.integrable hp) (G.integrable hm)]
  rfl

theorem bias_mean_le (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) (i : V) :
    (∫ x, G.bias x i ∂G.μ) ≤ G.delta i / G.d i := by
  have he : G.delta i / G.d i = 2 * ((∫ x, x i ∂G.μ) / G.d i) - 1 := by
    rw [G.delta_eq, sub_div, div_self (G.box.pos _).ne', mul_div_assoc]
  have hh := div_nonneg (G.delta_nonneg i) (G.box.pos i).le
  rw [G.bias_mean]
  linarith only [G.floor hπ ho i, he, hh]

theorem bias_mean_one (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) (i : V) :
    (∫ x, G.bias x i ∂G.μ) ≤ 1 := by
  have hh : (∫ x, x i ∂G.μ) ≤ G.d i :=
    (G.left.mono G.box (continuous_apply i).continuousOn continuousOn_const
      (fun _ hx => hx.2 i)).trans_eq (G.left.const G.box _)
  rw [G.bias_mean]
  exact (sub_le_self _ (by linarith only [G.floor hπ ho i])).trans ((div_le_one (G.box.pos i)).mpr hh)

theorem mean_bias_nonneg (i : V) : 0 ≤ ∫ x, G.bias x i ∂G.μ :=
  integral_nonneg_of_ae ((G.left.ae_mem G.box).mono fun x hx => G.bias_nonneg x hx i)

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
