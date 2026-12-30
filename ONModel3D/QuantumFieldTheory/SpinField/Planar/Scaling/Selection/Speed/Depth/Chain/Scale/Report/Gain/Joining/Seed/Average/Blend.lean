module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Average.LocalArray
import Mathlib.Tactic.Positivity

/-! A finite average preserves the full positive part estimate and the exponential layer budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

variable {ι : Type} {I : Finset ι} {Y : ι → LocalArray A}

def blend (I : Finset ι) (Y : ι → LocalArray A) : LocalArray A :=
  fun v => (I.card:ℝ)⁻¹ • ∑ i ∈ I, Y i v

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem area_blend (I : Finset ι) (Y : ι → LocalArray A) (v : Site) (L n : ℕ) (x : Word A R) :
    area (blend I Y) v L n x = (I.card:ℝ)⁻¹ * ∑ i ∈ I, area (Y i) v L n x := by
  have he (w : Site) (z : Site → A) :
      partialField (blend I Y w) (3*L) z =
        (I.card:ℝ)⁻¹ * ∑ i ∈ I, partialField (Y i w) (3*L) z := by
    simp only [partialField,blend,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,← mul_sum]
    exact congrArg ((I.card:ℝ)⁻¹ * ·) sum_comm
  simp_rw [area,he]
  rw [← mul_sum,sum_comm]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem loss_blend (hI : I.Nonempty) (p : Letters A) (Y : ι → LocalArray A)
    (v : Site) (L n : ℕ) (x z : Word A R) :
    loss p (blend I Y) v L n x z =
      (I.card:ℝ)⁻¹ * ∑ i ∈ I, loss p (Y i) v L n x z := by
  have hc : (I.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hI.card_pos).ne'
  simp only [loss,area_blend,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hc]

omit [MeasurableSingletonClass A] in
theorem Bill.blend (hI : I.Nonempty) (h : ∀ i ∈ I, Bill p (Y i) v M L R η) :
    Bill p (Seed.blend I Y) v M L R η := by
  intro D hD ξ he
  let Z := fun i (x z : Word A (8*R)) => max 0 (loss p (Y i) v L (3*R+2*L) x z)
  have hc : 0 < (I.card:ℝ) := Nat.cast_pos.mpr hI.card_pos
  have h₀ (x z : Word A (8*R)) (i : ι) : 0 ≤ Z i x z := le_max_left _ _
  refine le_trans (b := payment ξ (fun x z => (I.card:ℝ)⁻¹ * ∑ i ∈ I, Z i x z))
    (payment_mono he.nonneg ?_) ?_
  · intro x z _
    refine max_le (mul_nonneg (inv_pos.mpr hc).le (sum_nonneg fun i _ => h₀ x z i)) ?_
    rw [loss_blend hI]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_max_right _ _) (inv_pos.mpr hc).le
  rw [payment_scale,payment_sum]
  have hb : (∑ i ∈ I, payment ξ (Z i)) ≤ (I.card:ℝ)*(D*η) :=
    (sum_le_card_nsmul _ _ _ (fun i hi => h i hi D hD ξ he)).trans_eq (nsmul_eq_mul _ _)
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel_left₀ hc.ne' _)

theorem Valid.blend (hI : I.Nonempty) (hk : 1 ≤ k) (h : ∀ i ∈ I, Valid p t k d D (Y i)) :
    Valid p t k d D (Seed.blend I Y) := by
  refine ⟨fun v => ?_,fun v L hL R hR => Bill.blend hI (fun i hi => (h i hi).trial v L hL R hR)⟩
  have h₁ := Decays.sum (S := I) (f := fun i => Y i v) (D := fun _ => D)
    (fun i hi => (h i hi).tail v) hk
  have h₂ := h₁.scale (I.card:ℝ)⁻¹
  have hc : 0 < (I.card:ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [sum_const,nsmul_eq_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_cancel_left₀ hc.ne'] at h₂
  exact h₂

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
