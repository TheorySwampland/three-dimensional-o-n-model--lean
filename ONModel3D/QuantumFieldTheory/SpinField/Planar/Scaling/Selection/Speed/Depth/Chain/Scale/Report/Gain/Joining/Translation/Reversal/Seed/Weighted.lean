module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Slice

/-! Sum the exact occupancy classes against the actual forward signal. Width covariance turns this into the required signed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

variable {T : Reading W} (sites : W → Finset Site)

def activation (hs : Measurable sites) (Y : Finset Site) (n : ℕ) :=
  part sites hs Y (D.reverse x n)

theorem exit_read (h : D.Scaled T) (n k j : ℕ) (μ : N W) :
    N.eval _ (D.exit n k μ) (T η j) = D.evaluate T n k j μ := by
  change N.eval _ (D.lower _ μ) _ = N.eval W μ _
  rw [lower,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [N.pull_apply,id_eq]
  exact (D.scale_iff _ _).mpr (h.scale η _ le_rfl (width_lower ..) (width_upper ..) j) w

def terminalRead (T : Reading W) (η : Wide) (j : ℕ) : N W →ₗ[ℝ] ℝ where
  toFun μ := N.eval W μ (T η j)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem weighted (hs : Measurable sites) (hv : ∀ w, sites w ⊆ X)
    (hd : D.closed) (h : D.Scaled T) (hm : m ≤ n) (j : ℕ) :
    ∑ Y ∈ X.powerset, t^m * N.eval W (D.activation x sites hs Y m) (T η j) =
      Acceleration.Start.weightedRead (D.evaluate T n) (D.physical x t n) t m j := by
  have he := Precision.Shuffle.weighted t (D.exit n) (D.physical x t n)
    (terminalRead T η j) (D.evaluate T n) (a := m) (j := j)
    (fun k _ μ => D.exit_read h n k j μ)
  rw [D.recovered x t hd hm,map_smul,smul_eq_mul] at he
  rw [← he,← mul_sum]
  refine congrArg (_ * ·) ?_
  change ∑ Y ∈ X.powerset, terminalRead T η j (D.activation x sites hs Y m) = _
  rw [← map_sum,show ∑ Y ∈ X.powerset, D.activation x sites hs Y m = D.reverse x m
    from parts sites hs hv _]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
