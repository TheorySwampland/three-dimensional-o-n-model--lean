module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scope

/-! The restricted comparison propagates through the charged channels at a common total differentiation order. -/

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

variable {U : Type} [MeasurableSpace U] {Y Z : Finset Site} {C : ℝ}
    (E : Record F U η θ C Z) (sites : W → Finset Site) (whereAt : U → Finset Site)
    (φ : U → W)

namespace Scope

variable {D E sites whereAt φ} (s : Scope D E sites whereAt φ Y)
    {x : N W} {y : N U}

theorem lower (h : Equivalent sites Y φ s.measurable x y) (hab : a.val ≤ b.val) :
    Equivalent sites Y φ s.measurable (D.lower hab x) (E.lower hab y) := by
  intro f hf
  rw [Record.lower,Record.lower,N.eval_push,N.eval_push,h]
  · refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
    simp only [N.pre_apply,N.pull_apply,id_eq,s.graph]
  intro w hw
  rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem pass (h : Equivalent sites Y φ s.measurable x y) (n : ℕ) :
    Equivalent sites Y φ s.measurable (D.pass n x) (E.pass n y) := by
  intro f hf
  rw [Record.pass,Record.pass,N.eval_push,N.eval_push,h]
  · refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
    simp only [N.pre_apply,N.pull_apply,id_eq,s.graph]
  intro w hw
  rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem channel (h : Equivalent sites Y φ s.measurable x y) (hx : X.card ≤ n)
    (hz : Z.card ≤ n) (hk : k < n) (i : ℕ) :
    Equivalent sites Y φ s.measurable ((D.channel hx hk i).push x)
      ((E.channel hz hk i).push y) := by
  intro f hf
  rw [Channel.push_eval,Channel.push_eval,h]
  · refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
    rw [N.pre_apply]
    change N.eval _ (damp F _ (D.graph (φ w)) • D.run _ i (φ w)) f =
      N.eval _ (damp F _ (E.graph w) • E.run _ i w) (N.pre φ _ f)
    rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,s.graph,
      s.run _ (width_lower ..) (width_upper ..) _ _ hf]
  intro w hw
  change N.eval _ (damp F _ (D.graph w) • D.run _ i w) f = 0
  rw [map_smul,_root_.smul_apply,s.outside _ (width_lower ..) (width_upper ..) _ _ hf w hw,
    smul_zero]

end Scope

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
