module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Paired

/-! Lift the pointwise row formula to every normal diagram measure. This identity concerns the full region of integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


namespace Insertion

open Finset

variable {B : ℝ} (D : Insertion F u r X η θ B) {T : Reading F u r X}

def Velocity (T : Reading F u r X) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ m w,
    (∑ i ∈ range (m+1), N.eval _ (D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T a (m+1) w

theorem paired (h : Scaled T η θ) (hv : D.Velocity T) (n : ℕ) :
    (D.operation n).Paired n (D.evaluate T n) where
  relax := fun _ hk m μ => D.evaluate_pass h hk m μ
  insert := by
    intro k hk m μ
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    let a := width D.room (max n X.card) (k+1)
    let b := width D.room (max n X.card) k
    let K := D.channel (le_max_right n X.card) hl
    change (∑ i ∈ range (m+1), N.eval _ ((D.operation n).insert k i μ)
      (T a (m-i))) = ((m+1:ℕ):ℝ) * N.eval _ μ (T b (m+1))
    simp only [operation,dite_eq_left hl,Channel.push_eval]
    rw [← map_sum,← smul_eq_mul,← map_smul]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun w => ?_
    change Table.eval w (∑ i ∈ range (m+1), (K i).testTable (T a (m-i))) =
      Table.eval w (((m+1:ℕ):ℝ) • T b (m+1))
    rw [map_sum,map_smul]
    let d := damp F ((θ.val-η.val)/(max n X.card:ℕ)) (chart w).val
    change (∑ i ∈ range (m+1), N.eval _ (d • D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T b (m+1) w
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,hv a (width_lower ..) (width_upper ..),mul_left_comm]
    exact congrArg (fun x : ℝ => ((m+1:ℕ):ℝ) * x) (Scaled.pass D h hl _ _)

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
