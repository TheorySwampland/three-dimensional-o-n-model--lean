module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
import Mathlib.Logic.Equiv.Fin.Basic

/-! Only balanced signs survive the dipole reading. Reordering those
signs identifies the full coordinate sum with a sum over paired labels,
including all coincidences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open Detect (Row)
open Heat (cosine)
open Heat.Sign (charge coefficient)
open Reheat.Reconstruction (Balanced unbalanced)

variable {β A W : ℝ} {ν : Collision.State} {m r n : ℕ} {u v : Site} {s : Fin m → Bool}

theorem outer_unbalanced (hν : Row β ν) (u v : Site) (hs : ¬ Balanced s) (x : Fin m → Site) :
    outer ν (dipole u v) (cosine (charge s x)) = 0 := by
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  let y : Fin (m+2) → Site := Fin.cons u (Fin.cons v x)
  have h₀ := unbalanced ha hs x
  have h₁ := unbalanced ha (mt (Insertion.append_balanced true s) hs) y
  have h₂ := unbalanced ha (mt (Insertion.append_balanced false s) hs) y
  rw [Heat.Sign.charge_positive] at h₁
  rw [Heat.Sign.charge_negative] at h₂
  change readCharge ν (dipole u v * charge s x) = 0 at h₁
  change readCharge ν (charge s x / dipole u v) = 0 at h₂
  rw [outer,(expect_reader hν 0).cosines,← read_cosine,← read_cosine,← read_cosine,
    mul_comm (charge s x),h₀,h₁,h₂,add_zero,zero_div,zero_div,sub_zero]

theorem signed_sum (hν : Row β ν) (hm : m ≤ n) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ k ≤ n, (∑ b : Labels r k, outer ν (dipole u v) (cosine (word Subtype.val b))) ≤
      W * A^(2*k)) (s : Fin m → Bool) :
    (∑ x : Fin m → Point r, outer ν (dipole u v) (cosine (charge s (Subtype.val ∘ x)))) ≤
      W * A^m := by
  by_cases hs : Balanced s
  · obtain ⟨k,e,he⟩ := hs.arrange
    have hk : k+k = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    let E : (Fin m → Point r) ≃ Labels r k :=
      (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Fin.appendEquiv k k).symm
    refine le_trans (le_of_eq ?_) ((hw k (by omega)).trans_eq (by rw [two_mul,hk]))
    refine Fintype.sum_equiv E _ _ fun x => ?_
    rw [← Insertion.charge_reindex e,he,← Exterior.gridWord_eq]
    rfl
  simp only [outer_unbalanced hν u v hs,sum_const_zero]
  positivity

private theorem coefficient_abs (s : Fin m → Bool) (i : Fin m → Fin 2) :
    |coefficient s i| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_prod]
  refine prod_eq_one fun j _ => ?_
  unfold Heat.Sign.phase
  split_ifs <;> simp

theorem tuple_bound (hν : Row β ν) (hp : 0 < readCharge ν (dipole u v))
    (hm : m ≤ n) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ k ≤ n, (∑ b : Labels r k, outer ν (dipole u v) (cosine (word Subtype.val b))) ≤
      W * A^(2*k)) (i : Fin m → Fin 2) :
    (∑ x : Fin m → Point r, |outer ν (dipole u v) (fun σ => ∏ j, (σ (x j).val).val (i j))|) ≤
      W * A^m := by
  let l := outer ν (dipole u v)
  let Y := fun (s : Fin m → Bool) (x : Fin m → Point r) =>
    l (cosine (charge s (Subtype.val ∘ x)))
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^m by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ∑ s, Y s x := by
      refine sum_le_sum fun x _ => ?_
      rw [← abs_of_pos (show 0 < (2:ℝ)^m by positivity),← abs_mul]
      refine le_trans (le_of_eq (congrArg abs (spin_outer hν u v i (Subtype.val ∘ x)))) ?_
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => ?_)
      rw [abs_mul,abs_of_nonneg (outer_nonneg hν hp _)]
      exact mul_le_of_le_one_left (outer_nonneg hν hp _) (coefficient_abs s i)
    _ ≤ ∑ _s : Fin m → Bool, W * A^m := by
      rw [sum_comm]
      exact sum_le_sum fun s _ => signed_sum hν hm hA hW hw s
    _ = _ := by simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
