module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Outer
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cubic average commutes with the centered deviation and
does not increase its calibrated moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Finset MeasureTheory Reference
open Selection.Meet.Reading (project fiber)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add site_box digit)
open Tier (average rotate Symmetric average_apply)
open Selection.Meet.Taylor (table)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {β : Group3 →* Equiv.Perm A} {m n k : ℕ} {p : Letters A} {d D : ℝ}
    {f : ∀ r, Word A r → ℝ}

local notation "c₃" => (Fintype.card Group3:ℝ)⁻¹

theorem remainder_average (h : Symmetric β p) (x : Word A n) :
    Carrier.remainder p (box n) (energy (average β f) n) x =
      c₃ * ∑ g, Carrier.remainder p (box n) (energy f n) (carryWord β g n x) := by
  have hcard : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Carrier.remainder,energy_average,h.mass,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hcard.ne']

theorem boundary_average (h : Symmetric β p) (m : ℕ) (x : Word A n) :
    boundary p (box n) (box m) (energy (average β f) n) (project sdiff_subset x) =
      c₃ * ∑ g, boundary p (box n) (box m) (energy f n)
        (project sdiff_subset (carryWord β g n x)) := by
  unfold boundary
  simp_rw [border_carry h]
  unfold border
  simp_rw [remainder_average h]
  symm
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,mul_left_comm]

theorem deviation_average (h : Symmetric β p) (m : ℕ) (x : Word A n) :
    Relative.deviation p m n (average β f) x =
      c₃ * ∑ g, Relative.deviation p m n f (carryWord β g n x) := by
  rw [Relative.deviation,remainder_average h,boundary_average h,← mul_sub,← sum_sub_distrib]
  rfl

private theorem average_power (u : Group3 → ℝ) (k : ℕ) :
    |c₃*∑ g, u g|^k ≤ c₃*∑ g, |u g|^k := by
  have hcard : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _ : Group3, c₃ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hcard.ne']
  have he := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := univ) (w := fun _ : Group3 => c₃)
    (p := fun g => |u g|) (fun _ _ => (inv_pos.mpr hcard).le) hw (fun _ _ => abs_nonneg _)
  simp only [smul_eq_mul,← mul_sum] at he
  rw [abs_mul,abs_of_pos (inv_pos.mpr hcard)]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs _ _) (inv_pos.mpr hcard).le) k).trans he

theorem calibrated_average (h : Symmetric β p) (hp : ∀ V x, 0 < entries p V x) (hk : 1 ≤ k)
    (hf : Relative.Calibrated p k d D f) : Relative.Calibrated p k d D (average β f) := by
  refine ⟨h.average_decays hp (by omega) hf.decays,?_⟩
  intro hp' m n hm hn
  let v := Relative.deviation p m n f
  let w (x : Word A n) := entries p (box n) x
  have hcard : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  have ht : ∑ x, w x * |v x| ^ k ≤ D*Real.exp (-(d*n)) := hf.tail hp' m n hm hn
  have he (g : Group3) : (∑ x, w x * |v (carryWord β g n x)|^k) =
      ∑ x, w x * |v x|^k := by
    refine Fintype.sum_equiv (carryWord β g n) _ _ fun x => ?_
    rw [show w (carryWord β g n x) = w x from h.mass g n x]
  change ∑ x, w x * |Relative.deviation p m n (average β f) x|^k ≤ _
  simp_rw [deviation_average h]
  calc
    _ ≤ ∑ x, w x * (c₃ * ∑ g, |v (carryWord β g n x)|^k) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (average_power (fun g => v (carryWord β g n x)) k) (hp _ x).le
    _ = c₃ * ∑ g, ∑ x, w x * |v (carryWord β g n x)|^k := by
      conv_rhs => rw [sum_comm,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum,mul_left_comm]
    _ = ∑ x, w x * |v x|^k := by
      simp only [he,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hcard.ne']
    _ ≤ _ := ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
