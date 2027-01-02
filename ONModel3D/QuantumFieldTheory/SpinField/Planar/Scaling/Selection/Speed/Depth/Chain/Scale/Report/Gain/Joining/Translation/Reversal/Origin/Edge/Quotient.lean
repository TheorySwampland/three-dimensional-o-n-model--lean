module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first variation of a normalized error is a single centered insertion. Both changing sheet derivatives cancel before any estimate is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {E : Type} [MeasurableSpace E]
    {l : Filter ℝ} {p q : ℝ → Table.Map E} {d : Table.Map E}
    {x y : ℝ → N E} {x₀ y₀ : N E}

theorem quotient_slope (hl : l ≤ 𝓝[≠] (0:ℝ))
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (hq : ContinuousAt q 0) (h₀ : p 0 = q 0) (hd : HasDerivAt (fun t => p t - q t) d 0)
    (hn : N.eval _ y₀ (q 0) = 1) :
    Tendsto (fun t =>
      (N.eval _ (x t) (p t) / N.eval _ (y t) (p t) -
        N.eval _ (x t) (q t) / N.eval _ (y t) (q t)) / t)
      l (𝓝 (N.eval _ x₀ d - N.eval _ x₀ (q 0) * N.eval _ y₀ d)) := by
  have hq' := hq.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  have hp' : Tendsto p l (𝓝 (q 0)) := by
    simpa only [h₀,sub_add_cancel] using
      (hd.continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)).add hq'
  have hp₁ := pair_limit hy hp'
  have hq₁ := pair_limit hy hq'
  rw [hn] at hp₁ hq₁
  have h := ((moving_slope hl hx h₀ hd).sub (((pair_limit hx hq').div hq₁ one_ne_zero).mul
    (moving_slope hl hy h₀ hd))).div hp₁ one_ne_zero
  rw [div_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [hp₁.eventually_ne one_ne_zero,hq₁.eventually_ne one_ne_zero,
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).filter_mono hl]
    with t hp ht ht'
  simp only [Pi.div_apply]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
