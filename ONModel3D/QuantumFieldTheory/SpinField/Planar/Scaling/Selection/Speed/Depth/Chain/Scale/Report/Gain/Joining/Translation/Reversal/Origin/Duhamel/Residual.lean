module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Derivative

/-! At a strict intermediate price the actual discrepancy is a bounded table, even when the input can have arbitrarily many legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}

def residual (D : Record F W η θ B X) (T : Reading W) : Reading W :=
  fun a m => (∑ i ∈ range (m+1), D.insertRow a i (T a (m-i))) -
    ((m+1:ℕ):ℝ) • T a (m+1)

theorem matching (hs : D.Scaled T) (m : ℕ) : D.Matches fun a => T a m :=
  fun a b ha hab hb => (D.scale_iff _ _).mpr (hs.scale a b ha.le hab hb m)

theorem residual_apply (hd : D.Natural) (hs : D.Scaled T) {a : Wide}
    (ha : η.val < a.val) (hb : a.val ≤ θ.val) (m : ℕ) (w : W) :
    residual D T a m w =
      (∑ i ∈ range (m+1), N.eval W (D.run a i w) (T a (m-i))) -
        ((m+1:ℕ):ℝ) * T a (m+1) w := by
  rw [residual,← Table.eval_apply,map_sub,map_sum,map_smul,smul_eq_mul,Table.eval_apply]
  refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
  exact D.insertRow_eq hd (matching hs (m-i)) a ha hb i w

theorem residual_difference (hd : D.Natural) (hs : D.Scaled T)
    {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val) :
    Difference (D.tighten ha hb) T (residual D T) := by
  intro b h₁ h₂ m w
  rw [residual_apply hd hs (ha.trans_le h₁) h₂,add_sub_cancel]
  rfl

theorem residual_scale (hd : D.Natural) (hs : D.Scaled T)
    {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val) :
    (D.tighten ha hb).Scaled (residual D T) := by
  constructor
  intro b c h₁ h₂ h₃ m
  have h₀ := ha.trans_le h₁
  apply (D.scale_iff _ _).mp
  intro w
  rw [residual_apply hd hs h₀ (h₂.trans h₃),
    residual_apply hd hs (h₀.trans_le h₂) h₃,mul_sub,mul_sum,mul_left_comm _ ((m+1:ℕ):ℝ),
    matching hs (m+1) b c h₀ h₂ h₃ w]
  refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
  exact (hd b c h₀ h₂ h₃ i w _ _ (matching hs (m-i) b c h₀ h₂ h₃)).symm

theorem scaled_tighten (hs : D.Scaled T)
    {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val) :
    (D.tighten ha hb).Scaled T :=
  ⟨fun b c h₁ h₂ h₃ => hs.scale b c (ha.le.trans h₁) h₂ h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
