module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Fixed.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed

/-! Apply the signed probe bound at fixed exterior sites. The signed
stack and its absolute companion have identical vacuum denominators,
so the same positive scalar normalizes all three block readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter Replica
open Collision.Ring (Stack spinUnit spinUnit_pos)
open Collision.Evolution (Fits FitsAt Budget BudgetAt Band)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}

theorem fixed_paid_at (hf : FitsAt Q A S) (W : Peak.Windows) (η : ℝ) {K u : ℝ}
    (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ p q : List Site,
      Paid W n (Ring.link ν z n) η K u (fixed ν z S n p q) (fixed ν z S.absolute n p q) := by
  filter_upwards [hf.absolute_field] with n hn p q
  have hb := fixed_block baseMap ν z S n p q (F := 1) continuous_const (extra_base ν z S n)
  have hr := fixed_block (readMap W n) ν z S n p q
    (Free.continuous_probe (dose W z n)) (extra_read W ν z S n)
  have hp := fixed_block (u • priceMap W n (Ring.link ν z n) η K) ν z S.absolute n p q
    (Free.continuous_cost_fixed (Free.edge ν) (dose W z n) (near W n η) K u)
    (fun U V => extra_price W ν z S.absolute n U V η K u)
  rw [baseMap_apply] at hb
  rw [readMap_apply] at hr
  rw [LinearMap.smul_apply, smul_eq_mul, priceMap_apply, hn.2.1, hn.2.2] at hp
  have hC : 0 ≤ spinUnit z n ^ (p.length + q.length) /
      Layer.vacuum ν (S.field z n) Finset.univ / 2 ^ (p.length + q.length) :=
    div_nonneg (div_nonneg (pow_pos (spinUnit_pos z n) _).le (Layer.vacuum_pos ν _ _).le)
      (by positivity)
  unfold Paid
  rw [hb, hr, hp, abs_mul, abs_of_nonneg hC]
  refine ⟨mul_nonneg hC (Free.block_nonneg Q.control.free _ _ _), ?_⟩
  exact (mul_le_mul_of_nonneg_left (Free.signed Q.control.free
    (Layer.total (S.field z n) Finset.univ) p q (dose_nonneg W z n) (near W n η) hK hu)
    hC).trans_eq (by rw [mul_add, mul_left_comm _ (K + (4*u)⁻¹)])

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem fixed_paid (hf : Fits Q A S) (W : Peak.Windows) (η : ℝ) {K u : ℝ}
    (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ p q : List Site,
      Paid W n (Ring.link ν z n) η K u (fixed ν z S n p q) (fixed ν z S.absolute n p q) :=
  fixed_paid_at hf.general W η hK hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
