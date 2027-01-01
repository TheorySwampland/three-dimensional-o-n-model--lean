module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Forget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the single-site response and the remaining labelled
packets in separate quarters of the target rate. The unmarked
forcing keeps its original coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset
open Acceleration.Register (Cluster Packet size output title constant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n d : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset (Finset (Finset Site))}

open Acceleration.Cluster (Budget price)
open Translation.Packet (choices mem_choices)

variable {A E : Type} [Fintype A] [NormedAddCommGroup E]
    {L r Z : ℝ} {P : Finset (Finset Site)}

def weighted (q : ℝ) (Y : Finset Site) (a : A → E) :=
  (q^2)^(Y.card-1) * Activity.size a

theorem weighted_add (q : ℝ) (Y : Finset Site) (a b : A → E) :
    weighted q Y (a+b) ≤ weighted q Y a + weighted q Y b := by
  rw [weighted,weighted,weighted,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Activity.size,Activity.size,Activity.size,← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem weighted_single {a : A → E} (hY : Y.card ≠ 1 → a = 0)
    (hc : 0 ≤ Z) (h : Y.card = 1 → Activity.size a ≤ Z) :
    weighted q Y a ≤ Z := by
  by_cases hh : Y.card = 1
  · simpa only [weighted,hh,Nat.sub_self,pow_zero,one_mul] using h hh
  simpa only [weighted,hY hh,Activity.size,Pi.zero_apply,norm_zero,sum_const_zero,mul_zero] using hc

theorem weighted_choices (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (f : Finset (Finset Site) → A → E)
    (hf : ∀ D ∈ choices m H P Y,
      Activity.size (f D) ≤ Acceleration.Cluster.price q C (size D) D.card * t^(order D)) :
    weighted q Y (∑ D ∈ choices m H P Y, f D) ≤ ε*t := by
  refine (mul_le_mul_of_nonneg_left (Lift.size_sum _ _) (by positivity :
    0 ≤ (q^2)^(Y.card-1))).trans ?_
  exact remainder hH hm (fun D hD => (mem_choices.mp hD).2) hb ht hs hf

theorem step (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C (r/4) q)
    (ht : 0 ≤ t) (hs : q^6*t ≤ 1) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (a : A → E) (hY : Y.card ≠ 1 → a = 0)
    (ha : Y.card = 1 → Activity.size a ≤ r/4*t + L*Z)
    (f : Finset (Finset Site) → A → E)
    (hf : ∀ D ∈ choices m H P Y,
      Activity.size (f D) ≤ Acceleration.Cluster.price q C (size D) D.card * t^(order D)) :
    weighted q Y (a + ∑ D ∈ choices m H P Y, f D) ≤ r/2*t + L*Z := by
  have hp := hb.target
  refine (weighted_add ..).trans ?_
  refine (add_le_add (weighted_single hY (add_nonneg (mul_nonneg hp.le ht)
    (mul_nonneg hL hZ)) ha) (weighted_choices hH hm hb ht hs f hf)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
