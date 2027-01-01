module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Transfer

/-! One neighborhood of convergence works for every measured input, including inputs pulled back from another chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W U : Type} [MeasurableSpace W] [MeasurableSpace U] {F : Frame κ}
    {η θ a : Wide} {B : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W} {R : Reading W} {R' : Reading U}

theorem Motion.converges (h : Motion D T 0) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (he : R a 0 = T a 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : N W, continuation R a x t = ↑(N.eval _ x (T a t)) := by
  filter_upwards [expands (h.analytic a ha hb)] with t ht x
  rw [continuation_real]
  refine congrArg Complex.ofReal ?_
  have hs := ht.mapL (N.eval _ x)
  rw [zero_add] at hs
  refine Eq.trans ?_ hs.tsum_eq
  refine tsum_congr fun j => ?_
  rw [h.identify hr ha hb he,map_smul,smul_eq_mul,mul_comm]

theorem Motion.pulled (h : Motion D T 0) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (he : R a 0 = T a 0)
    (P : N U →L[ℝ] N W) (hp : ∀ j y, N.eval _ y (R' a j) = N.eval _ (P y) (R a j)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : N U, continuation R' a x t = ↑(N.eval _ (P x) (T a t)) := by
  filter_upwards [h.converges hr ha hb he] with t ht x
  rw [← ht (P x)]
  simp only [continuation,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
