module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Forget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restore

/-! Release the unused tags of the empty continuation. The initial graph is vacant at every width, so the vacuum price absorbs the complete change of normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Network Network.Flow MeasureTheory
open Activation.Record (Reading series vacuum)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open scoped Classical

variable {κ W V : Type} [MeasurableSpace W] [MeasurableSpace V] {F : Frame κ}
    {η θ a b : Wide} {B C t : ℝ} {X Y : Finset Site}
    {M : Activation.Record F W a b C X} {D : Activation.Record F V η θ B Y}
    {T : Reading V} {R : Reading W} {w : W} {v : V}
    {x : ℕ → N W} {sites : W → Finset Site} {hs : Measurable sites}

theorem vacuum_price (h : D.Scaled T) (hv : D.graph v = empty)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (t : ℝ) :
    series T a (vacuum a v) t = series T θ (vacuum θ v) t := by
  refine tsum_congr fun k => congrArg (· * t^k) ?_
  have ht := h.scale a θ ha hb le_rfl k v
  rw [hv,price_empty,price_empty] at ht
  simpa only [vacuum,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] using ht

theorem vacuum_projection (h : D.Scaled T) (hv : D.graph v = empty)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (hw : ∀ k, R a k w = T a k v)
    (he : ∀ i, M.activation x sites hs ∅ i = if i = 0 then vacuum a w else 0) :
    series T θ (vacuum θ v) t = (M.readPanel x sites hs R t ∅).re := by
  have h₀ : M.activation x sites hs ∅ 0 = vacuum a w := by simp only [he,ite_true]
  have h₁ (k : ℕ) : M.activation x sites hs ∅ (k+1) = 0 := by simp [he]
  rw [← vacuum_price h hv ha hb,Activation.Record.readPanel,
    Activation.Record.empty_re (W := fun _ => W) h₀ h₁]
  refine tsum_congr fun k => ?_
  simp only [vacuum,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
