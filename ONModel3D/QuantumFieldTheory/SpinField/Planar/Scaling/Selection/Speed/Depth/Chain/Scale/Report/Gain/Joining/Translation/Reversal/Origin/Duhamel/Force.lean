module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Cancel

/-! Insert the physical row at the actual intermediate price. The forcing table is the local operation minus the derivative, including its sign. -/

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

def Difference (D : Record F W η θ B X) (T U : Reading W) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ m w,
    (∑ i ∈ range (m+1), N.eval _ (D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T a (m+1) w + U a m w

theorem forced (hs : D.Scaled T) (hu : D.Scaled U) (hv : Difference D T U) (n : ℕ) :
    Forced (D.operation n) n (D.evaluate T n) (D.evaluate U n) where
  relax := fun _ hk m μ => D.evaluate_pass hs hk m μ
  insert := by
    intro k hk m μ
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    let a := width D.room (max n X.card) (k+1)
    let b := width D.room (max n X.card) k
    let K := D.channel (le_max_right n X.card) hl
    change (∑ i ∈ range (m+1), N.eval _ ((D.operation n).insert k i μ)
      (T a (m-i))) = ((m+1:ℕ):ℝ) * N.eval _ μ (T b (m+1)) + N.eval _ μ (U b m)
    simp only [operation,dite_eq_left hl,Acceleration.Start.Channel.push_eval]
    rw [← map_sum,← smul_eq_mul,← map_smul,← map_add]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun w => ?_
    change Table.eval w (∑ i ∈ range (m+1), (K i).testTable (T a (m-i))) =
      Table.eval w (((m+1:ℕ):ℝ) • T b (m+1) + U b m)
    rw [map_add,map_sum,map_smul,smul_eq_mul]
    let d := Acceleration.Start.damp F ((θ.val-η.val)/(max n X.card:ℕ)) (D.graph w)
    change (∑ i ∈ range (m+1), N.eval _ (d • D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T b (m+1) w + U b m w
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,hv a (width_lower ..) (width_upper ..),mul_add,mul_left_comm]
    exact congrArg₂ (· + ·) (congrArg (fun c : ℝ => ((m+1:ℕ):ℝ)*c)
      (Scaled.pass D hs hl _ _)) (Scaled.pass D hu hl _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
