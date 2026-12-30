module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Expand a polynomial over the sites of its cube. The absolute values
of its weights cancel the volume and the magnetic unit in the estimate
for the paired labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Fold (Word polynomial scale)
open Stress.Fixed.Construction.Displacement.Report.Expansion (word_properties)
open Detect (Row)
open Heat (cosine)
open Length.Weak (level level_pos weight_eq)

variable {β A W B N ε : ℝ} {ν : Collision.State} {m r n R : ℕ} {u v : Site}
    {X : Observable}

private theorem signal_product (hν : Row β ν) (hp : 0 < readCharge ν (dipole u v))
    (hl : Reader β R (outer ν (dipole u v))) (hm : m ≤ n) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ k ≤ n, (∑ b : Labels r k, outer ν (dipole u v) (cosine (word Subtype.val b))) ≤
      W * A^(2*k)) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ)
    (hb : ∀ j, ∀ x ∈ box r, |w j x| ≤ B) :
    |outer ν (dipole u v) (∏ j, Signal.field (box r) (w j) (i j))| ≤ W * (B*A)^m := by
  let a := fun x : Fin m → Point r => ∏ j, w j (x j).val
  let P := fun (x : Fin m → Point r) (σ : SpinConfiguration 2) =>
    ∏ j, (σ (x j).val).val (i j)
  have he : (∏ j, Signal.field (box r) (w j) (i j)) = fun σ => ∑ x, a x * P x σ := by
    funext σ
    have hh (j) : Signal.field (box r) (w j) (i j) σ =
        ∑ x : Point r, w j x.val * (σ x.val).val (i j) :=
      (Finset.sum_coe_sort (box r) (fun x => w j x * (σ x).val (i j))).symm
    simp only [Finset.prod_apply,hh,Fintype.prod_sum,prod_mul_distrib]
    rfl
  have ha (x : Fin m → Point r) : |a x| ≤ B^m := by
    rw [show a x = ∏ j, w j (x j).val from rfl,abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hb j _ (x j).property)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  have hB : 0 ≤ B^m := by
    let z : Point r := ⟨0,mem_box_norm.mpr (by simp)⟩
    exact (abs_nonneg _).trans (ha (fun _ => z))
  rw [he,hl.sum univ a (X := P) (fun x => continuous_spinProduct (N := 2) i (Subtype.val ∘ x))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x, B^m * |outer ν (dipole u v) (P x)| := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha x) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (tuple_bound hν hp hm hA hW hw i) hB).trans_eq
        (by rw [mul_pow]; ring)

private theorem scale_le (hν : Row β ν) (hr : 1 ≤ r) (n : ℕ) :
    (n:ℝ) / scale ν r * ((box r).card * level β r) ≤ 27*n := by
  have hb := Length.in_band hν.band
  have hg := level_pos hb hr
  have h₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₁ : (r:ℝ)^3 * level β r ≤ scale ν r := by
    rw [← weight_eq hb hr,hν.state]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Length.mono hb (show r ≤ 2*r by omega)) (by positivity))
  have h₂ : 0 < scale ν r := (mul_pos (by positivity) hg).trans_le h₁
  have hc : ((box r).card:ℝ) ≤ 27*(r:ℝ)^3 := by
    have h := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hr
    norm_num at h
    exact h
  have h₃ := (mul_le_mul_of_nonneg_right hc hg.le).trans ((mul_assoc ..).le.trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
  rw [div_mul_eq_mul_div,div_le_iff₀ h₂]
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg n)).trans_eq (by ring)

def allowance (n : ℕ) := (27*(n:ℝ)+1)^n

theorem allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance; positivity

private theorem word_bound (hν : Row β ν) (hp : 0 < readCharge ν (dipole u v))
    (hl : Reader β R (outer ν (dipole u v))) (hr : 1 ≤ 3*r) (hW : 0 ≤ W)
    (hw : ∀ k ≤ n, (∑ b : Labels (3*r) k, outer ν (dipole u v) (cosine (word Subtype.val b))) ≤
      W * ((box (3*r)).card * level β (3*r))^(2*k)) (hX : Word ν n r X) :
    |outer ν (dipole u v) X| ≤ W * allowance n := by
  obtain ⟨m,hm,i,w,hb,rfl⟩ := hX
  have hg := level_pos (Length.in_band hν.band) hr
  have hs : 0 ≤ scale ν (3*r) := Real.sqrt_nonneg _
  refine (signal_product hν hp hl hm (by positivity) hW hw i w hb).trans
    (mul_le_mul_of_nonneg_left ?_ hW)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  exact (pow_le_pow_left₀ (by positivity) ((scale_le hν hr n).trans
    (le_add_of_nonneg_right zero_le_one)) m).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hm)

theorem polynomial_bound (hν : Row β ν) (hp : 0 < readCharge ν (dipole u v))
    (hl : Reader β R (outer ν (dipole u v))) (hr : 1 ≤ 3*r) (hW : 0 ≤ W)
    (hw : ∀ k ≤ n, (∑ b : Labels (3*r) k, outer ν (dipole u v) (cosine (word Subtype.val b))) ≤
      W * ((box (3*r)).card * level β (3*r))^(2*k)) (hX : X ∈ polynomial ν n r) :
    |outer ν (dipole u v) X| ≤ ((n:ℝ)+1)^2 * (W * allowance n) := by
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
      exact mul_le_mul (ha j) (word_bound hν hp hl hr hW hw (hZ j)) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hW (allowance_pos n).le)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg n)).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
