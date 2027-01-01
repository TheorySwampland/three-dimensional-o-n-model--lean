module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Operation

/-! At fixed labels transport a pointwise derivative law to a normal
functional on the full marked graph space. The same operation carries
the updates of the graph and of the private labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

namespace Record

variable (D : Record F W η θ B X)

abbrev Reading (W : Type) [MeasurableSpace W] := Wide → ℕ → Table.Map W

structure Scaled (T : Reading W) : Prop where
  scale : ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ m w, Slot.price F a.val (D.graph w) * T a m w = Slot.price F b.val (D.graph w) * T b m w

variable {T : Reading W}

theorem Scaled.pass (h : D.Scaled T) (hn : k < n) (m : ℕ) (w : W) :
    damp F ((θ.val-η.val)/n) (D.graph w) *
      T (Acceleration.Start.width D.room n (k+1)) m w = T (Acceleration.Start.width D.room n k) m w := by
  have ht := width_step D.room hn
  have ha := width_lower D.room n (k+1)
  have hb := width_upper D.room n k
  have hm : (Acceleration.Start.width D.room n (k+1)).val ≤ (Acceleration.Start.width D.room n k).val :=
    ht.trans_le (sub_le_self _ (div_nonneg (sub_nonneg.mpr D.room.le) (Nat.cast_nonneg _)))
  apply mul_left_cancel₀ (Slot.price_pos F (Acceleration.Start.width D.room n k).val (D.graph w)).ne'
  rw [← mul_assoc,price_damp,← ht]
  exact h.scale _ _ ha hm hb m w

def evaluate (T : Reading W) (n k m : ℕ) : N W →ₗ[ℝ] ℝ where
  toFun μ := N.eval _ μ (T (Acceleration.Start.width D.room (max n X.card) k) m)
  map_add' := fun μ ν => by rw [map_add]; rfl
  map_smul' := fun c μ => by rw [map_smul]; rfl

theorem evaluate_pass (h : D.Scaled T) (hk : k < n) (m : ℕ)
    (μ : N W) :
    D.evaluate T n (k+1) m ((D.operation n).relax k μ) = D.evaluate T n k m μ := by
  change N.eval _ (D.pass (max n X.card) μ) _ = N.eval _ μ _
  rw [pass,N.eval_push]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun w => ?_
  rw [N.pull_apply]
  exact Scaled.pass D h (hk.trans_le (le_max_left _ _)) m w

def Velocity (T : Reading W) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ m w,
    (∑ i ∈ range (m+1), N.eval _ (D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T a (m+1) w

theorem paired (h : D.Scaled T) (hv : D.Velocity T) (n : ℕ) :
    (D.operation n).Paired n (D.evaluate T n) where
  relax := fun _ hk m μ => D.evaluate_pass h hk m μ
  insert := by
    intro k hk m μ
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    let a := Acceleration.Start.width D.room (max n X.card) (k+1)
    let b := Acceleration.Start.width D.room (max n X.card) k
    let K := D.channel (le_max_right n X.card) hl
    change (∑ i ∈ range (m+1), N.eval _ ((D.operation n).insert k i μ)
      (T a (m-i))) = ((m+1:ℕ):ℝ) * N.eval _ μ (T b (m+1))
    simp only [operation,dite_eq_left hl,Acceleration.Start.Channel.push_eval]
    rw [← map_sum,← smul_eq_mul,← map_smul]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun w => ?_
    change Table.eval w (∑ i ∈ range (m+1), (K i).testTable (T a (m-i))) =
      Table.eval w (((m+1:ℕ):ℝ) • T b (m+1))
    rw [map_sum,map_smul]
    let d := damp F ((θ.val-η.val)/(max n X.card:ℕ)) (D.graph w)
    change (∑ i ∈ range (m+1), N.eval _ (d • D.run a i w) (T a (m-i))) =
      ((m+1:ℕ):ℝ) * T b (m+1) w
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,hv a (width_lower ..) (width_upper ..),mul_left_comm]
    exact congrArg (fun x : ℝ => ((m+1:ℕ):ℝ) * x) (Scaled.pass D h hl _ _)

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
