module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Fiber

/-! Use the actual selected parent count to pay for compressed supports, including the two-activity case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset Marked} {w : Marked → ℝ}

private theorem power (hq : 1 ≤ q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (hd : 2 ≤ n) :
    (q^3)^n * t^n ≤ t := by
  have h₀ := zero_lt_one.trans_le hq
  have hu : q^3*t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide : 3 ≤ (6:ℕ))) ht).trans hs
  rw [← mul_pow]
  refine (pow_le_pow_of_le_one (by positivity) hu hd).trans ?_
  rw [show (q^3*t)^2 = q^6*t*t by ring]
  exact mul_le_of_le_one_left ht hs

theorem order_bound {v : Mark D} (h : Draw.Cluster m H v) (hH : 0 ≤ H)
    (hm : 54*H ≤ width m) (hq : 1 ≤ q) (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : q^6*t ≤ 1) :
    (q^2)^((output m v).card-1) * (Cluster.price q C (size D) D.card * t^(Fast.order D)) ≤
      t * (C/q)^size D := by
  have hp := one_pos.trans_le hq
  have hn := Draw.positive_degree h
  have hl := Cluster.size_lower h.1
  rw [← mul_assoc]
  by_cases he : D.card = 1 ∧ 2 ≤ size D
  · have hc : 2*(output m v).card ≤ size D := by
      obtain ⟨X,rfl⟩ := card_eq_one.mp he.1
      have hh := h.1.connected _ (mem_singleton_self X)
      rw [Register.size,sum_singleton] at he ⊢
      rw [Draw.output,singleton_biUnion]
      exact Draw.small hh hH hm he.2 v
    rw [Fast.order,ite_eq_right (by omega : size D ≠ 1),he.1,pow_one,mul_comm t]
    exact mul_le_mul_of_nonneg_right (Cluster.retained hq hC hc he.2) ht
  have hu : 2 ≤ Fast.order D ∧ D.card ≤ Fast.order D := by unfold Fast.order; split <;> omega
  refine (mul_le_mul_of_nonneg_right (Cluster.usual hq hC (Draw.output_card v h.1 hH hm))
    (pow_nonneg ht (Fast.order D))).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hq) hu.2)
    (pow_nonneg ht _)).trans (power hq ht hs hu.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
