module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Remove one new dipole, in the original free spin state. The
remainder costs only ordinary pair bounds between the old opposite
legs and between either new endpoint and an old leg. No bound on
the new dipole is imposed, even at coincident lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Collision NonGaussian Bridge.Arm
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : State} {t C : ℝ} {P N : List Site} {a b : Site}

def cost (C : ℝ) (p n : ℕ) := (n : ℝ) * (C * ((p.factorial : ℝ) * C ^ p))

def word (ν : State) (t : ℝ) (P N : List Site) :=
  t ^ (P.length + N.length) * (siteMoment ν P N).re

def edge (ν : State) (t : ℝ) (a b : Site) := t ^ 2 * twoPoint ν (a - b)

variable (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t) (hC : 0 ≤ C)

include hν

theorem symmetric (a b : Site) : edge ν t b a = edge ν t a b := by
  rw [edge, edge, ← Threshold.twoPoint_neg hν (b-a), neg_sub]

private theorem ginibre (a b : Site) (P N : List Site) :
    2 * (siteMoment ν P N).re * twoPoint ν (a-b) ≤
      (siteMoment ν (a :: P) (b :: N)).re + (siteMoment ν (b :: P) (a :: N)).re := by
  have h := Dipole.corr_ginibre hν (labels P / labels N) (evaluation a / evaluation b)
  rw [Dipole.corr_dipole hν] at h
  have he : labels P / labels N * (evaluation a / evaluation b) =
      evaluation a * labels P / (evaluation b * labels N) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have hf : labels P / labels N / (evaluation a / evaluation b) =
      evaluation b * labels P / (evaluation a * labels N) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [he, hf] at h
  simp only [siteMoment_re, labels_cons]
  exact h

include ht

theorem lower (a b : Site) (P N : List Site) :
    2 * (edge ν t a b * word ν t P N) ≤
      word ν t (a :: P) (b :: N) + word ν t (b :: P) (a :: N) := by
  have h := mul_le_mul_of_nonneg_left (ginibre hν a b P N) (pow_nonneg ht (P.length+N.length+2))
  simp only [word, edge, List.length_cons, show P.length+1+(N.length+1) = P.length+N.length+2
    by omega, pow_add]
  simp only [pow_add] at h
  linarith only [h]

include hC

theorem upper (ha : ∀ y ∈ N, edge ν t a y ≤ C)
    (hp : ∀ x ∈ P, ∀ y ∈ b :: N, edge ν t x y ≤ C) :
    word ν t (a :: P) (b :: N) ≤ edge ν t a b * word ν t P N + cost C P.length N.length := by
  have h := mul_le_mul_of_nonneg_left (siteMoment_remove hν a P (b :: N))
    (pow_nonneg ht (P.length + N.length + 2))
  rw [List.map_cons, List.sum_cons, List.erase_cons_head, mul_add] at h
  unfold word
  rw [List.length_cons, List.length_cons,
    show P.length+1+(N.length+1) = P.length+N.length+2 by omega]
  refine h.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [edge, pow_add, mul_comm (t ^ (P.length + N.length)), mul_mul_mul_comm]
  rw [← List.sum_map_mul_left]
  let d := C * ((P.length.factorial : ℝ) * C ^ P.length)
  refine le_trans (legSum_mono (L := N) (g := fun _ => d) ?_) ?_
  · intro y hy
    have hn : ((b :: N).erase y).length = N.length := by
      rw [List.length_erase_of_mem (List.mem_cons_of_mem b hy), List.length_cons, Nat.add_sub_cancel]
    have hu := scaled_siteMoment_le hν t P ((b :: N).erase y) hC
      (fun x hx z hz => hp x hx z (List.erase_subset hz))
    have hz := scaled_siteMoment_nonneg hν t P ((b :: N).erase y)
    rw [hn] at hu hz
    rw [pow_add, mul_comm (t ^ (P.length + N.length)), mul_mul_mul_comm]
    exact mul_le_mul (ha y hy) hu hz hC
  rw [legSum_const]
  exact le_rfl

theorem remainder (ha : ∀ y ∈ N, edge ν t a y ≤ C) (hb : ∀ y ∈ N, edge ν t b y ≤ C)
    (hp : ∀ x ∈ P, ∀ y ∈ a :: b :: N, edge ν t x y ≤ C) :
    |word ν t (a :: P) (b :: N) - edge ν t a b * word ν t P N| ≤ cost C P.length N.length := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr
    (upper hν ht hC ha fun x hx y hy => hp x hx y (List.mem_cons_of_mem _ hy)), ?_⟩
  have h := upper hν ht hC hb (b := a) (fun x hx y hy =>
    hp x hx y (by simp only [List.mem_cons] at hy ⊢; tauto))
  rw [symmetric hν a b] at h
  linarith only [lower hν ht a b P N, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
