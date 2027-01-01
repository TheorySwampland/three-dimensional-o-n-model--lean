module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single multisite input pays by compression of its title.
Several inputs pay by smallness of the activity. The exceptional
single-site linear response is estimated separately. -/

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

open Acceleration.Cluster (Budget price usual retained)

def order (D : Finset (Finset Site)) := if size D = 1 then 2 else D.card

private theorem absorb_power (hq : 1 ≤ q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (hd : 2 ≤ n) :
    (q^3)^n * t^n ≤ t := by
  have h₀ := zero_lt_one.trans_le hq
  have hu : q^3*t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide : 3 ≤ (6:ℕ))) ht).trans hs
  rw [← mul_pow]
  refine (pow_le_pow_of_le_one (by positivity) hu hd).trans ?_
  rw [show (q^3*t)^2 = q^6*t*t by ring]
  exact mul_le_of_le_one_left ht hs

theorem order_bound (h : Cluster m H D) (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hq : 1 ≤ q) (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : q^6*t ≤ 1) :
    (q^2)^((output m D).card-1) * (Acceleration.Cluster.price q C (size D) D.card * t^(order D)) ≤
      t * (C/q)^size D := by
  have hp := one_pos.trans_le hq
  have hn : 1 ≤ D.card := card_pos.mpr h.connected.1
  have hl : D.card ≤ size D := by
    unfold Acceleration.Register.size
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s := D) (f := fun _ => 1) (g := Finset.card) (fun X hx =>
        card_pos.mpr (h.1.connected X hx).1))
  rw [← mul_assoc]
  by_cases he : D.card = 1 ∧ 2 ≤ size D
  · have hc : 2*(output m D).card ≤ size D := by
      obtain ⟨X,hX⟩ := card_eq_one.mp he.1
      have hh := h.1.connected X (by rw [hX]; exact mem_singleton_self _)
      have hx : size D = X.card := by simp [hX,Acceleration.Register.size]
      rw [hx,hX,output,Finset.singleton_biUnion]
      exact Acceleration.Register.title_card hh hH hm (hx ▸ he.2)
    rw [order,ite_eq_right (by omega : size D ≠ 1),he.1,pow_one,mul_comm t]
    exact mul_le_mul_of_nonneg_right (retained hq hC hc he.2) ht
  have hu : 2 ≤ order D ∧ D.card ≤ order D := by unfold order; split <;> omega
  refine (mul_le_mul_of_nonneg_right (usual hq hC (h.1.output_card hH hm))
    (pow_nonneg ht (order D))).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hq) hu.2)
    (pow_nonneg ht _)).trans (absorb_power hq ht hs hu.1)

theorem remainder {w : Finset (Finset Site) → ℝ} (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (h : ∀ D ∈ S, Cluster m H D ∧ output m D = Y)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (hw : ∀ D ∈ S, w D ≤ Acceleration.Cluster.price q C (size D) D.card * t^(order D)) :
    (q^2)^(Y.card-1) * ∑ D ∈ S, w D ≤ ε*t := by
  rw [mul_sum]
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact mul_nonneg hb.target.le ht
  obtain ⟨D,hD⟩ := he
  obtain ⟨y,hy⟩ := (h D hD).1.2.1
  rw [(h D hD).2] at hy
  refine packet_sum (y := y) (fun W hW =>
    ⟨(h W hW).1,by rw [(h W hW).2]; exact hy⟩) hb ht ?_
  intro W hW
  rw [← (h W hW).2]
  refine (mul_le_mul_of_nonneg_left (hw W hW) (by positivity)).trans ?_
  exact order_bound (h W hW).1 hH hm hb.one (zero_le_one.trans hb.input) ht hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
