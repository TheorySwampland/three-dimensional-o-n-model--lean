module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Test
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Polynomial

/-! Polynomial tests of a signed reader reduce to absolute means of its point readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open Panel (allowance allowance_pos scale_le)
open Stress.Fixed.Construction.Displacement.Fold (Word polynomial scale)
open Stress.Fixed.Construction.Displacement.Report.Expansion (word_properties)

variable {l : Observable → ℝ} {W : ℝ} {X : Observable}

private theorem signals (hl : Reader β R l) (i : Fin m → Fin 2)
    (w : Fin m → Site → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ∀ x ∈ box r, |w j x| ≤ B)
    (hs : (∑ x : Fin m → Point r, |l (spin i x)|) ≤ W * A^m) :
    |l (∏ j, Signal.field (box r) (w j) (i j))| ≤ W * (B*A)^m := by
  let a := fun x : Fin m → Point r => ∏ j, w j (x j).val
  have he : (∏ j, Signal.field (box r) (w j) (i j)) = fun σ => ∑ x, a x * spin i x σ := by
    funext σ
    have hh (j) : Signal.field (box r) (w j) (i j) σ =
        ∑ x : Point r, w j x.val * (σ x.val).val (i j) :=
      (Finset.sum_coe_sort (box r) (fun x => w j x * (σ x).val (i j))).symm
    simp only [Finset.prod_apply,hh,Fintype.prod_sum,prod_mul_distrib]
    rfl
  have ha (x : Fin m → Point r) : |a x| ≤ B^m := by
    rw [show a x = ∏ j, w j (x j).val from rfl,abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hw j _ (x j).property)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  rw [he,hl.sum univ a (spin_continuous i)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x : Fin m → Point r, B^m * |l (spin i x)| := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha x) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (pow_nonneg hB _)).trans_eq (by rw [mul_pow]; ring)

/-- Total coefficient bound for the finite-degree polynomial class. -/
theorem polynomial_bound (hν : Row β ν) (hl : Reader β R l) (hr : 1 ≤ 3*r) (hW : 0 ≤ W)
    (hw : ∀ m ≤ n, ∀ i : Fin m → Fin 2, (∑ x : Fin m → Point (3*r), |l (spin i x)|) ≤
      W * ((box (3*r)).card * level β (3*r))^m) (hX : X ∈ polynomial ν n r) :
    |l X| ≤ ((n:ℝ)+1)^2 * (W * allowance n) := by
  have hword (Y) (hY : Word ν n r Y) : |l Y| ≤ W * allowance n := by
    obtain ⟨m,hm,i,w,hb,rfl⟩ := hY
    have hg := level_pos (Length.in_band hν.band) hr
    have hs : 0 ≤ scale ν (3*r) := Real.sqrt_nonneg _
    refine (signals hl i w (by positivity : 0 ≤ (n:ℝ)/scale ν (3*r)) hb (hw m hm i)).trans
      (mul_le_mul_of_nonneg_left ?_ hW)
    exact (pow_le_pow_left₀ (by positivity) ((scale_le hν hr n).trans
      (le_add_of_nonneg_right zero_le_one)) m).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hm)
  obtain ⟨m,hm,a,Z,ha,hZ,rfl⟩ := hX
  have he : (∑ j, a j • Z j) = fun σ => ∑ j, a j * Z j σ := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  rw [he,hl.sum univ a (X := Z) (fun j => (word_properties (hZ j)).1)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (n:ℝ) * (W * allowance n) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha j) (hword _ (hZ j)) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hW (allowance_pos n).le)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg n)).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
