module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single high-energy exponent bounds every integer moment.
The price of the original support is uniformly of degree four. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer)
open Letter.Packet.Field.Annulus (fraction High Gap)
open Letter.Period.Local (physical_gap price late early)
open LocalTest (regular reverse)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ α : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem cylinder_moments (hg : Gap v.system α) (ha : α ≤ 4) :
    ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ t n : ℕ, ∀ f : (↥(box n) → A) → ℝ,
      High v.system (v.cylinder f) →
      let y := (Hilbert.tests v.q).expand (box n) f
      lpNorm ((step v.fixed ^ t) y) p v.q.toMeasure ≤
        C * (((fraction m).val ^ α)^t * (Orbit.weight 4 n * lpNorm y p v.q.toMeasure)) := by
  obtain ⟨K,hK,hk⟩ := price (one_lt_two.trans v.wide) ha
  let d := (fraction m).val ^ α
  have hd : 0 < d := Real.rpow_pos_of_pos (fraction m).property _
  have hd' : d ≤ 1 :=
    Real.rpow_le_one (fraction m).property.le (Annulus.fraction_unit v.wide).2
      ((by norm_num : (0:ℝ) ≤ 3).trans hg.1.le)
  intro p hp
  obtain ⟨C,hC,h⟩ := late v hg hp
  have hC' := zero_le_one.trans hC
  refine ⟨C*K,by positivity,?_⟩
  intro t n f hf y
  let x : regular v.fixed := ⟨y,supported_regular v.fixed (N := n+1)
    ((source v.fixed).localize_expand (T := box n) (Finset.Subset.refl _) f)⟩
  let N := lpNorm y p v.q.toMeasure
  have hN : 0 ≤ N := lpNorm_nonneg
  obtain ⟨j,hj,hi⟩ := hk n
  have hw : 0 ≤ Orbit.weight 4 n := zero_le_one.trans (Orbit.weight_one _ _)
  have hr (k : ℕ) : C * (d^k * N) ≤ C*K * (d^(j+2+k) * (Orbit.weight 4 n * N)) := by
    refine (le_mul_of_one_le_right (show 0 ≤ C*(d^k*N) by positivity) hi).trans_eq ?_
    change C * (d^k*N) * (K*d^(j+2)*Orbit.weight 4 n) = _
    rw [pow_add]
    ring
  change lpNorm ((step v.fixed ^ t) x.val) p v.q.toMeasure ≤
    C*K * (d^t * (Orbit.weight 4 n * N))
  rw [← reverse_power_val]
  rcases le_total (j+2) t with ht | ht
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    refine le_trans ?_ (hr k)
    refine norm_of_pair hp (by positivity) _ ?_
    intro T g q hpq
    rw [reverse_power_val]
    exact h n j k hj f hf T g q hpq
  have he := hr 0
  rw [pow_zero,one_mul,add_zero] at he
  refine (early v.estimates (by omega : 1 ≤ p) x t).trans ?_
  refine ((le_mul_of_one_le_left hN hC).trans he).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd' ht) (mul_nonneg hw hN))
      (mul_nonneg hC' hK)

theorem high_absolute (he : Outer v) (x : regular v.fixed) (hx : readings he x = 0) :
    Absolute (fun t : ℕ => ((scaledReverse v.estimates)^t) x) := by
  obtain ⟨α,ha,hg⟩ := physical_gap v.system
  exact readings_absolute he hg.1 (cylinder_moments v hg ha) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
