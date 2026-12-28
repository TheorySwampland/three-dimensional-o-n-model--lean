module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Test
import Mathlib.Tactic.Ring

/-! Deleting a nonempty family of barriers. Apply inclusion-exclusion
to a pair of copies with exactly the same deletions. A factor touching
a barrier has constant one, so the alternating product vanishes below
the number of barriers, even after both projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine
open scoped Classical

variable {Ω Y Z B U V I : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V} {k : ℕ}
    {S : Finset I} {F : I → Ω → Direction} {G : Ω → Direction}

/-- G collects the factors away from the candidate gaps.
F i collects all factors meeting candidate i. -/
def weight (S : Finset I) (F : I → Ω → Direction) (G : Ω → Direction)
    (J : Finset I) (x : Ω) : Direction :=
  G x * ∏ i ∈ S \ J, F i x

theorem cancel_pair (hk : k < S.card)
    (hf : ∀ i ∈ S, ∀ x ∈ s, constantCoeff (F i x) = 1) {x y : Ω}
    (hx : x ∈ s) (hy : y ∈ s) (G : Ω → Direction) :
    ∑ J ∈ S.powerset, (-1:ℝ)^J.card * coeff k
      (weight S F G J x * weight S F G J y) = 0 := by
  let A i := F i x * F i y
  have hd : (X : Direction)^S.card ∣ ∏ i ∈ S, (A i - 1) := by
    rw [← prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun i hi => X_dvd_iff.mpr ?_
    simp only [map_sub, A, map_mul, hf i hi x hx, hf i hi y hy, one_mul, map_one, sub_self]
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd (G x * G y)) k hk
  rw [prod_sub, mul_sum, map_sum] at h
  refine Eq.trans (sum_congr rfl fun J _ => ?_) h
  rw [← coeff_C_mul]
  congr 1
  simp only [weight, A, prod_mul_distrib, prod_const_one, mul_one, map_pow, map_neg, map_one]
  ring

theorem product_project (s : Finset Ω) (q : Ω → ℝ) (a : Ω → Y) (d : Ω → Z)
    (f : Ω → Direction) (x : Ω) :
    project s q a f x * project s q d f x =
      ∑ y ∈ s, ∑ z ∈ s, C (kernel s q a x y * kernel s q d x z) * (f y * f z) := by
  rw [project_eq, project_eq, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem cancel_project (hk : k < S.card)
    (hf : ∀ i ∈ S, ∀ x ∈ s, constantCoeff (F i x) = 1) (q : Ω → ℝ)
    (a : Ω → Y) (d : Ω → Z) (x : Ω) (G : Ω → Direction) :
    ∑ J ∈ S.powerset, (-1:ℝ)^J.card * coeff k
      (project s q a (weight S F G J) x * project s q d (weight S F G J) x) = 0 := by
  simp only [product_project, map_sum, coeff_C_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  simp only [mul_left_comm ((-1:ℝ)^_), ← mul_sum, cancel_pair hk hf hy hz G, mul_zero]

theorem cancel_defect (hk : k < S.card)
    (hf : ∀ i ∈ S, ∀ x ∈ s, constantCoeff (F i x) = 1) (q : Ω → ℝ)
    (b : Ω → B) (u : Ω → U) (v : Ω → V) (x : Ω) (G : Ω → Direction) :
    ∑ J ∈ S.powerset, (-1:ℝ)^J.card *
      coeff k (defect b u v s q (weight S F G J) x) = 0 := by
  simp only [defect, map_sub, mul_sub, sum_sub_distrib, cancel_project hk hf, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
