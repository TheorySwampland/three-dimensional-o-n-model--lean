module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite transition rows realize every iterate of the actual
stationary L² posterior. Fine support is allowed to extend beyond
the ancestors needed to produce the terminal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference Reading Reading.Orbit UniqueCFT.Report Finset
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} {K : Channel b A}

theorem private_of_cell (hc : ∀ j ∈ K.cell, ∀ k, 2 * |j k| < (b:ℤ)) :
    Private K := by
  intro x y j k he
  funext i
  have hh := congrFun he i
  change b • x i + j.val i = b • y i + k.val i at hh
  rw [nsmul_eq_mul,nsmul_eq_mul] at hh
  have hj := hc _ j.property i
  have hk := hc _ k.property i
  have hb : 0 ≤ (b:ℤ) := Int.natCast_nonneg _
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have hm := mul_le_mul_of_nonneg_left (show x i + 1 ≤ y i by omega) hb
    linarith only [hm,hh,hj,hk,le_abs_self (j.val i),neg_le_abs (k.val i)]
  · exact h
  have hm := mul_le_mul_of_nonneg_left (show y i + 1 ≤ x i by omega) hb
  linarith only [hm,hh,hj,hk,le_abs_self (k.val i),neg_le_abs (j.val i)]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hk : K.push q = q) {S V : Finset Site}

def marginal (hk : K.push q = q) (S : Finset Site) :=
  Taylor.table q (Reverse.positive hk) S

theorem transfer (S : Finset Site) (g : (↥S → A) → ℝ) (f : Hilbert q) :
    (marginal hk S).mean (fun y => g y * (source hk).average S y (step hk f)) =
      (marginal hk (K.support S)).mean (fun x =>
        (K.block S x).mean g * (source hk).average (K.support S) x f) := by
  unfold Law.mean
  simp_rw [mul_left_comm (marginal hk S |>.mass _) (g _)]
  have he (y : ↥S → A) :
      (marginal hk S).mass y * (source hk).average S y (step hk f) =
      ∑ x, Reverse.joint K q S x y * (source hk).average (K.support S) x f := by
    change entries q S y * (Hilbert.sample q (Reverse.positive hk)).average S y
      (Reverse.posterior (source hk) hk f) = _
    rw [Reverse.report]
    exact Reverse.pair _ _ hk (source hk) _ _
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change g y * (Reverse.joint K q S x y * _) = entries q (K.support S) x * _
  rw [Reverse.joint]
  ring

theorem iterate (S : Finset Site) (g : (↥S → A) → ℝ) (n : ℕ) (f : Hilbert q) :
    (marginal hk S).mean (fun y => g y * (source hk).average S y ((step hk ^ (n+1)) f)) =
      (marginal hk (inputs K S n)).mean (fun x =>
        (rows K S n x).mean g * (source hk).average (inputs K S n) x f) := by
  induction n generalizing f with
  | zero => rw [zero_add,pow_one]; exact transfer hk S g f
  | succ n ih =>
    rw [pow_succ (step hk) (n+1),mul_apply_eq_comp,ih]
    rw [transfer hk (inputs K S n) (fun x => (rows K S n x).mean g) f]
    simp only [inputs,rows,Law.bind_mean]
    rfl

def expanded {n : ℕ} (h : inputs K S n ⊆ V) (x : ↥V → A) :=
  rows K S n (Reading.project h x)

theorem test {n : ℕ} (h : inputs K S n ⊆ V) (g : (↥S → A) → ℝ) (f : Hilbert q) :
    (marginal hk S).mean (fun y => g y * (source hk).average S y ((step hk ^ (n+1)) f)) =
      (marginal hk V).mean (fun x =>
        (expanded h x).mean g * (source hk).average V x f) := by
  rw [iterate,Law.mean,Law.mean,← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := Reading.project (A := A) h) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  change entries q (inputs K S n) x * _ = _
  rw [mul_left_comm,← (source hk).marginal h,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [expanded,(mem_filter.mp hz).2]
  exact mul_left_comm _ _ _

theorem push {n : ℕ} (h : inputs K S n ⊆ V) (g : (↥S → A) → ℝ) :
    (marginal hk V).mean (fun x => (expanded h x).mean g) = (marginal hk S).mean g := by
  have he (t : ℕ) : (step hk ^ t) (Hilbert.tests q).one = (Hilbert.tests q).one := by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ,mul_apply_eq_comp,constant,ih]
  have ht := test hk h g (Hilbert.tests q).one
  simp only [he,Sample.average_one,mul_one] at ht
  exact ht.symm

theorem joint {n : ℕ} (h : inputs K S n ⊆ V) (g : (↥S → A) → ℝ) (a : (↥V → A) → ℝ) :
    (marginal hk S).mean (fun y => g y * (source hk).average S y
      ((step hk ^ (n+1)) ((Hilbert.tests q).expand V a))) =
      (marginal hk V).mean (fun x => (expanded h x).mean g * a x) := by
  rw [test hk h]
  simp_rw [(source hk).average_expand (show V ⊆ V from le_rfl)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
