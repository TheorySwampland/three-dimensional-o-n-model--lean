module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Covariance
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Signed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignOrder
import Mathlib.Tactic

/-! The order on the sign orbit of a fixed spin configuration is the order of its hidden coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open FixedCenter.Large.Radial (toUnit)
open FixedCenter.Large.Sign (energy load)

variable {I : Type}

def polarity (σ : I → Spin N) (i : I) : ℤˣ := if 0 ≤ axis σ i then 1 else -1

def encode (σ : I → Spin N) : (I → Bool) ≃ (I → ℤˣ) :=
  (Equiv.piCongrRight fun _ => toUnit).trans (Equiv.mulRight (polarity σ))

def signed (σ : I → Spin N) (i : I) (ε : I → ℤˣ) := unit (polarity σ i) * bit i ε

theorem signed_encode (σ : I → Spin N) (i : I) (b : I → Bool) :
    signed σ i (encode σ b) = unit (toUnit (b i)) := by
  change unit (polarity σ i) * unit (toUnit (b i) * polarity σ i) = _
  rw [FixedCenter.Large.Sign.unit_mul, mul_left_comm, ← sq, FixedCenter.Large.Sign.unit_sq, mul_one]

theorem mono_unit : Monotone fun b => unit (toUnit b) := by
  intro a b hab
  cases a <;> cases b <;> first | exact le_rfl | exact absurd hab (by decide) | norm_num [unit,toUnit]

theorem signed_mono (σ : I → Spin N) (i : I) : Monotone fun b => signed σ i (encode σ b) := by
  simp only [signed_encode]
  exact fun _ _ hab => mono_unit (hab i)

theorem coord (σ : I → Spin N) (i : I) (ε : I → ℤˣ) :
    axis (flip 0 ε σ) i = signed σ i ε * |axis σ i| := by
  have h : unit (polarity σ i) * |axis σ i| = axis σ i := by
    by_cases ha : 0 ≤ axis σ i
    · simp [polarity, ha, abs_of_nonneg]
    · simp [polarity, ha, abs_of_neg (not_le.mp ha), unit]
  rw [signed, mul_comm _ (bit i ε), mul_assoc, h]
  exact FixedCenter.Large.Sign.flip_hidden _ _ _

theorem action_flip (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (ε : T → ℤˣ) :
    action β p h (flip 0 ε σ) = energy (interaction β p) (axis (flip 0 ε σ)) +
      load (fun _ => h) (axis (flip 0 ε σ)) + Sign.remainder β p σ := by
  rw [Sign.action_split]
  exact congrArg (_ + ·) (Sign.blind_remainder ε σ)

theorem action_order (hβ : 0 ≤ β) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (b d : T → Bool) :
    let H := fun u => action β p h (flip 0 (encode σ u) σ)
    H b + H d ≤ H (b ⊓ d) + H (b ⊔ d) := by
  let x u := axis (flip 0 (encode σ u) σ)
  have hm (i : T) : x (b ⊓ d) i = min (x b i) (x d i) ∧ x (b ⊔ d) i = max (x b i) (x d i) := by
    have m : Monotone fun u => unit (toUnit u) * |axis σ i| :=
      fun _ _ hab => mul_le_mul_of_nonneg_right (mono_unit hab) (abs_nonneg _)
    simp only [x, coord, signed_encode, Pi.inf_apply, Pi.sup_apply]
    exact ⟨m.map_min, m.map_max⟩
  have he : energy (interaction β p) (x b) + energy (interaction β p) (x d) ≤
      energy (interaction β p) (x (b ⊓ d)) + energy (interaction β p) (x (b ⊔ d)) := by
    simp only [energy, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num)
    rw [← mul_add, ← mul_add, (hm i).1, (hm j).1, (hm i).2, (hm j).2]
    exact mul_le_mul_of_nonneg_left (PhaseDiagram.Sign.pair_rearrange _ _ _ _)
      (Sign.interaction_nonneg hβ p i j)
  have hl : load (fun _ => h) (x b) + load (fun _ => h) (x d) =
      load (fun _ => h) (x (b ⊓ d)) + load (fun _ => h) (x (b ⊔ d)) := by
    simp only [load, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add, ← mul_add, (hm i).1, (hm i).2, min_add_max]
  dsimp only
  simp only [action_flip]
  dsimp only [x] at he hl
  linarith only [he,hl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
