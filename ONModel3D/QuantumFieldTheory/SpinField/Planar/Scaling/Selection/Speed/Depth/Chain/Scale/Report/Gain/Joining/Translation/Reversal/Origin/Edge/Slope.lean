module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Joint

/-! Differentiate the error of two readings on the same varying signed input. Continuity of the input at the origin suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {E : Type} [MeasurableSpace E]
    {l : Filter ℝ} {p q : ℝ → Table.Map E} {d : Table.Map E}
    {x y : ℝ → N E} {x₀ y₀ : N E}

theorem pair_limit (hx : Tendsto x l (𝓝 x₀)) (hq : Tendsto q l (𝓝 d)) :
    Tendsto (fun t => N.eval _ (x t) (q t)) l (𝓝 (N.eval _ x₀ d)) := by
  have hc : Continuous (fun z : N E × Table.Map E => N.eval E z.1 z.2) :=
    ((N.eval E).continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (x₀,d)).comp (hx.prodMk_nhds hq)

theorem moving_slope (hl : l ≤ 𝓝[≠] (0:ℝ)) (hx : Tendsto x l (𝓝 x₀))
    (h₀ : p 0 = q 0) (hd : HasDerivAt (fun t => p t - q t) d 0) :
    Tendsto (fun t => (N.eval _ (x t) (p t) - N.eval _ (x t) (q t)) / t)
      l (𝓝 (N.eval _ x₀ d)) := by
  have h : Tendsto (fun t : ℝ => t⁻¹ • (p t - q t)) l (𝓝 d) := by
    simpa only [zero_add,h₀,sub_self,sub_zero] using hd.tendsto_slope_zero.mono_left hl
  refine (pair_limit hx h).congr fun t => ?_
  rw [map_smul,map_sub,smul_eq_mul,div_eq_mul_inv,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
