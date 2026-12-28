module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average ordinary pairs at the actual endpoint windows. Their
separate labels remain independent even when their sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window

open NonGaussian Threshold Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Reverse (get)
open scoped ENNReal

local notation "ν" => XY.freeState betaChi

variable {N j r : ℕ} {V : Contact.Annulus} {x y : Site} {C : ℝ}

private theorem choose {I : Type} (s : Finset I) (i : Bool) (f g : I → ℝ≥0∞) :
    ∑ U ∈ s ×ˢ s, f (get U (!i)) * g (get U i) =
      (∑ a ∈ s, f a) * ∑ b ∈ s, g b := by
  rw [Finset.sum_product,Finset.sum_mul_sum]
  cases i
  · rw [Finset.sum_comm]
    rfl
  rfl

private noncomputable def averagePair (V : Contact.Annulus) (j : ℕ) (x y : Site)
    (f : Cell N → Cell N → ℝ≥0∞) :=
  ENNReal.ofReal (Contact.unit ν j) *
    ∑ a ∈ rim V N j x, ∑ b ∈ rim V N j y, f a b

private theorem factor (V : Contact.Annulus) (j : ℕ) (x y : Site)
    (i k : Bool) (f g : Cell N → Cell N → ℝ≥0∞) :
    mean ν V N j x y (fun U W => f (get U (!i)) (get W (!k)) * g (get U i) (get W k)) =
      averagePair V j x y f * averagePair V j x y g := by
  rw [mean,averagePair,averagePair,sq,mul_mul_mul_comm]
  congr 1
  rw [← choose (rim V N j x) i (fun a => ∑ b ∈ rim V N j y, f a b)
    (fun a => ∑ b ∈ rim V N j y, g a b)]
  exact Finset.sum_congr rfl fun U _ => choose (rim V N j y) k (f (get U (!i))) (g (get U i))

theorem rim_card :
    ((rim V N j x).card : ℝ) ≤ (box (2^j)).card := by
  apply Nat.cast_le.mpr
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun _ hi => (Finset.mem_filter.mp hi).2.1) Subtype.val_injective.injOn

private theorem difference {a b : Cell N} (ha : a ∈ rim V N j x) (hb : b ∈ rim V N j y) :
    a.val - b.val ∈ box (2*2^j) := by
  rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (Critical.mem_box_norm.mp (Finset.mem_filter.mp ha).2.1)
    (Critical.mem_box_norm.mp (Finset.mem_filter.mp hb).2.1))

private theorem normalized (hC : 0 ≤ C) (f : Cell N → Cell N → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hs : ∀ a ∈ rim V N j x, ∑ b ∈ rim V N j y, f a b ≤
      C * ((box (2^j)).card:ℝ) * axial ν (2^j)) :
    averagePair V j x y (fun a b => ENNReal.ofReal (f a b)) ≤ ENNReal.ofReal C := by
  have ha := axial_pos free_at_chi (2^j)
  have hb : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  unfold averagePair
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _),
    ← ENNReal.ofReal_mul (Contact.unit_pos free_at_chi _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [Contact.unit,Contact.window,Finset.card_product,Nat.cast_mul,
    inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right rim_card (by positivity)).trans_eq (by ring)

local notation "G" => freeGraph betaChi_pos.le (box N)

private theorem ordinary (hC : 0 ≤ C)
    (hm : boxSum ν (2*2^j) ≤ C * ((box (2^j)).card:ℝ) * axial ν (2^j)) :
    averagePair V j x y (fun a b : Cell N => ENNReal.ofReal (response G 1 a b)) ≤
      ENNReal.ofReal C :=
  normalized hC _ (response_nonneg G 1) fun _ ha =>
    (sum_response_le free_at_chi le_rfl _ (fun _ hb => difference hb ha)).trans hm

private theorem enhanced (hC : 0 ≤ C) (hr : axial ν r ≤ C * axial ν (2^j))
    (hm : boxSum ν (2*2^j) ≤ C * ((box (2^j)).card:ℝ) * axial ν (2^j)) :
    averagePair V j x y (fun a b : Cell N =>
      ENNReal.ofReal (axial ν r + twoPoint ν (a.val-b.val))) ≤ ENNReal.ofReal (2*C) := by
  apply normalized (by positivity) _ (fun _ _ => add_nonneg
    (axial_pos free_at_chi _).le (twoPoint_nonneg free_at_chi _))
  intro a ha
  have ht : ∑ b ∈ rim V N j y, twoPoint ν (a.val-b.val) ≤ boxSum ν (2*2^j) := by
    refine Finset.sum_le_sum_of_injOn (fun b : Cell N => a.val-b.val)
      (fun _ _ _ _ h => Subtype.ext (sub_right_inj.mp h)) ?_
      (fun _ _ => le_rfl) (fun _ _ _ => twoPoint_nonneg free_at_chi _)
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact difference ha hb
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul rim_card hr (axial_pos free_at_chi _).le (by positivity))
    (ht.trans hm)).trans_eq (by ring)

private theorem paired (U W : Cell N × Cell N) :
    read G 1 (pair U) (pair W) ≤
      ENNReal.ofReal (response G 1 U.2 W.1) * ENNReal.ofReal (response G 1 U.1 W.2) +
      ENNReal.ofReal (response G 1 U.2 W.2) * ENNReal.ofReal (response G 1 U.1 W.1) := by
  have h := Jump.wick G 1 U.2 U.1 W.1 W.2
  rw [response_comm G 1 W.2 U.1,response_comm G 1 W.1 U.1] at h
  rw [← ENNReal.ofReal_mul (response_nonneg ..),← ENNReal.ofReal_mul (response_nonneg ..),
    ← ENNReal.ofReal_add (mul_nonneg (response_nonneg ..) (response_nonneg ..))
      (mul_nonneg (response_nonneg ..) (response_nonneg ..))]
  exact ENNReal.ofReal_le_ofReal h

theorem average (hC : 0 ≤ C) (hr : axial ν r ≤ C * axial ν (2^j))
    (hm : boxSum ν (2*2^j) ≤ C * ((box (2^j)).card:ℝ) * axial ν (2^j))
    (V : Contact.Annulus) (N : ℕ) (x y : Site) :
    (∀ i k : Bool, mean ν V N j x y (fun U W =>
      ENNReal.ofReal (response (freeGraph betaChi_pos.le (box N)) 1 (get U (!i)) (get W (!k))) *
        ENNReal.ofReal (axial ν r + twoPoint ν ((get U i).val - (get W k).val))) ≤
          ENNReal.ofReal (2*C^2)) ∧
    mean ν V N j x y (fun U W =>
      read (freeGraph betaChi_pos.le (box N)) 1 (pair U) (pair W)) ≤ ENNReal.ofReal (2*C^2) := by
  let f := fun a b : Cell N => ENNReal.ofReal (response (freeGraph betaChi_pos.le (box N)) 1 a b)
  let g := fun a b : Cell N => ENNReal.ofReal (axial ν r + twoPoint ν (a.val-b.val))
  have hf : averagePair V j x y f ≤ ENNReal.ofReal C := ordinary hC hm
  have hg : averagePair V j x y g ≤ ENNReal.ofReal (2*C) := enhanced hC hr hm
  constructor
  · intro i k
    refine (factor V j x y i k f g).le.trans ((mul_le_mul' hf hg).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC,show C * (2*C) = 2*C^2 by ring]
  let h := fun (k : Bool) (U W : Cell N × Cell N) =>
    f (get U true) (get W (!k)) * f (get U false) (get W k)
  have hh (k : Bool) : mean ν V N j x y (h k) ≤ ENNReal.ofReal (C^2) := by
    refine (factor V j x y false k f f).le.trans ((mul_le_mul' hf hf).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC,sq]
  refine le_trans ?_ ((add_le_add (hh true) (hh false)).trans_eq ?_)
  · unfold mean
    rw [← mul_add,← Finset.sum_add_distrib]
    apply mul_le_mul_right
    refine Finset.sum_le_sum fun U _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun W _ => paired U W
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window
