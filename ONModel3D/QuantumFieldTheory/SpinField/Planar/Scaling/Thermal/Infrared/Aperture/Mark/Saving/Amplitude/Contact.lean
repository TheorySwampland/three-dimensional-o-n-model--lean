module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Table

/-! Bound a coupled contact by the common screened table plus the
first pair's failed time test, weighted by the actual time mark on
the unrestricted second bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude

open NonGaussian Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Amplitude
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

variable {N j : ℕ} {V : Contact.Annulus} {x y : Cell N} {S L r m : ℝ}
    {U W : Cell N × Cell N}

local notation "G" => Clock.graph τ N

private theorem heads {u v : List (Cell N)} (h : arms τ x U u v ≠ 0) :
    u.head? = some x ∧ v.head? = some x := by
  refine ⟨Cut.head_of_bare G (b := U.1) ?_,Cut.head_of_bare G (b := U.2) ?_⟩
  · intro hu
    exact h (by simp [arms,Cut.pair,hu])
  intro hv
  exact h (by simp [arms,Cut.pair,hv])

theorem contribution_le (hLS : L ≤ S) (hU : Out (ball x.val S) U)
    (hW : Out (ball x.val L) W) :
    contribution τ S L x y U W ≤
      clear G (ball x.val L) (ball x.val S) (fun _ _ _ => True) x y U W := by
  have hDH : ∀ i : Cell N, ball x.val L i → ball x.val S i :=
    fun _ h => lt_of_lt_of_le h hLS
  rw [← Cut.clear_eq G x y hDH hU hW,contribution]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v =>
    tsum_le_tsum fun w => tsum_le_tsum fun z => ?_
  split
  · rename_i h
    by_cases ha : arms τ x U u v = 0
    · rw [ha,zero_mul]
      exact zero_le
    by_cases hb : arms τ y W w z = 0
    · rw [hb,mul_zero]
      exact zero_le
    rw [ite_eq_left (clear_of_inside hLS (heads τ ha).1 (heads τ ha).2 (heads τ hb).1 (heads τ hb).2 h)]
    exact le_rfl
  exact zero_le

theorem outside {t : Site} (h : dist x.val t + L ≤ V.a/2 * 2^j)
    (hU : U ∈ ends V N j t) : Out (ball x.val L) U := by
  have hs (i : Cell N) (hi : i ∈ rim V N j t) : ¬ ball x.val L i := by
    have he := (Finset.mem_filter.mp hi).2.2.1
    rw [← dist_eq_norm] at he
    intro hb
    have hh := (dist_triangle i.val x.val t).trans_lt
      (add_lt_add_of_lt_of_le (show dist i.val x.val < L from hb) le_rfl)
    exact (not_lt_of_ge (show L + dist x.val t ≤ dist i.val t by rw [add_comm]; exact h.trans he)) hh
  exact ⟨hs _ (Finset.mem_product.mp hU).1,hs _ (Finset.mem_product.mp hU).2⟩

def penalty (V : Contact.Annulus) (N j : ℕ) (S L r m : ℝ) (x : Cell N) :=
  ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
    failure (Clock.graph τ N) (ball x.val L) (ball x.val S)
      (separated x.val r S m) x U

theorem penalty_le (V : Contact.Annulus) (S L r m : ℝ) (x : Cell N) :
    penalty τ V N j S L r m x ≤
      4 * ENNReal.ofReal ((Mark.marked τ N j x.val).read (Contact.Nearby V j x.val)) := by
  rw [nearby_read,penalty,mul_left_comm 4]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun U _ => failure_le G _ _ _ _ U

theorem coupled_le {V : Contact.Annulus} {x y : Cell N}
    (hLS : L ≤ S) (hl : L ≤ r) (hS : S ≤ V.a/2 * 2^j)
    (hd : dist x.val y.val + L ≤ V.a/2 * 2^j) :
    ENNReal.ofReal (Mark.coupled τ V N j S L x.val y.val) ≤
      mean ν V N j x.val y.val
        (common G (ball x.val L) (ball x.val S) (separated x.val r S m) x y) +
      penalty τ V N j S L r m x *
        ENNReal.ofReal ((Mark.marked τ N j y.val).read (Contact.Nearby V j y.val)) := by
  rw [coupled_eq,nearby_read,penalty,mean,mean,
    mul_mul_mul_comm (ENNReal.ofReal (Contact.unit ν j)),← sq,← mul_add]
  apply mul_le_mul_right
  rw [Finset.sum_mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U hU => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun W hW => ?_
  have hU' := outside (x := x) (L := S) (by simpa using hS) hU
  exact (contribution_le τ hLS hU' (outside hd hW)).trans (separated_total G hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude
end
