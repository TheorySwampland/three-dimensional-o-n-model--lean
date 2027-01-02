module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Norm

/-! The zeroth input is continuous in all the actual slot letters. The first-order prices and the moving sheet only have to satisfy the original size bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

variable {K C L : ℝ} {l : Filter ℝ}
    {Y : ℝ → Site → A → Space F (r/2) r {0}} {z : ℝ → V}

theorem row_limit (hl : l ≤ 𝓝 0) (h : ∀ᶠ t in l, Seed.Rows S J U (Y t) K C t)
    (x : Site) (a : A) : Tendsto (fun t => Y t x a) l (𝓝 (U x a)) := by
  have ht : Tendsto (fun t : ℝ => C * ‖t‖) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using ((continuous_norm.tendsto (0:ℝ)).const_mul C).mono_left hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h] with t hh
  rw [norm_sub_rev]
  exact hh.change _ _

theorem input_limit (hl : l ≤ 𝓝 0) (h : ∀ᶠ t in l, Seed.Rows S J U (Y t) K C t) :
    Tendsto (fun t => labelledSource S (z t) J U (Y t) t c 0) l
      (𝓝 (Seed.stamp F u r X ∅ (initialGraph S U c))) := by
  simp only [source_head,initialGraph,Seed.background]
  refine ((Seed.stamp F u r X ∅).continuous.tendsto _).comp ?_
  refine ((includeCell F r S.lower (Subset.rfl : X ⊆ X)).continuous.tendsto _).comp ?_
  let L := (Acceleration.Start.layout F S.pos le_rfl (Seed.rest X)).product θ S.protect S.small
  refine (L.cont.tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  exact row_limit S J U hl h _ _

theorem input_majorant (hl : l ≤ 𝓝[≠] (0:ℝ))
    (h : ∀ᶠ t in l, Seed.Rows S J U (Y t) K C t)
    (hX : X.Nonempty) (hB : Seed.allowance θ (K+C) ≤ B)
    (hv : ∀ᶠ t in l, ‖z t‖ ≤ L * ‖t‖) :
    ∀ᶠ t in l, ∀ n, ‖labelledSource S (z t) J U (Y t) t c n‖ ≤
      (max B (max 1 L))^(X.card+n) := by
  filter_upwards [h,hv,(show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).filter_mono hl]
    with t ht hz h₀
  exact labelled_bound S (z t) J U (Y t) t c ht hX h₀ hz
    (hB.trans (le_max_left ..)) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
