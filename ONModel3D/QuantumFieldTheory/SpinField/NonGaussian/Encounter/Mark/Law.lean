module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Position

/-! Independent selection of two local pairings at each site. The
outcome records the two positions when the selected pairings lie on
different open trails. All other outcomes are grouped into `none`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail

abbrev Choice := Option (ℕ × ℕ)

variable {I : Type} [DecidableEq I]

def choices (t u : List I) (x : I) : Finset Choice :=
  insert none (((positions x t) ×ˢ (positions x u)).image some)

theorem mem_choices {t u : List I} {x : I} {i j : ℕ} :
    some (i,j) ∈ choices t u x ↔ i ∈ positions x t ∧ j ∈ positions x u := by
  simp [choices]

def weight (n : I → ℕ) (t u : List I) (x : I) : Choice → ℝ
  | none => 1 - chance (n x) * ((t.count x:ℝ) * u.count x)
  | some _ => chance (n x)

def Fits (n : I → ℕ) (t u : List I) : Prop :=
  ∀ x, 2 * (t.count x + u.count x) ≤ n x

variable {n : I → ℕ} {t u : List I}

theorem weight_nonneg (h : Fits n t u) (x : I) (z : Choice) : 0 ≤ weight n t u x z := by
  cases z with
  | none => exact sub_nonneg.mpr (chance_le (h x))
  | some => exact chance_nonneg _

theorem weight_sum (n : I → ℕ) (t u : List I) (x : I) :
    ∑ z ∈ choices t u x, weight n t u x z = 1 := by
  rw [choices,Finset.sum_insert (by simp),Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp only [weight,Finset.sum_const, Finset.card_product,card_positions,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem weight_hit (n : I → ℕ) (t u : List I) (x : I) :
    (∑ z ∈ choices t u x, weight n t u x z * if z ≠ none then (1:ℝ) else 0) =
      chance (n x) * ((t.count x:ℝ) * u.count x) := by
  rw [choices,Finset.sum_insert (by simp),Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp [weight,card_positions,mul_comm]

variable [Fintype I]

def outcomes (t u : List I) := Fintype.piFinset (choices t u)

def average (n : I → ℕ) (t u : List I) (F : (I → Choice) → ℝ) : ℝ :=
  ∑ q ∈ outcomes t u, (∏ x, weight n t u x (q x)) * F q

theorem average_mono (h : Fits n t u) {F G : (I → Choice) → ℝ}
    (hg : ∀ q ∈ outcomes t u, F q ≤ G q) : average n t u F ≤ average n t u G :=
  Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hg q hq)
    (Finset.prod_nonneg fun _ _ => weight_nonneg h _ _)

theorem average_congr (n : I → ℕ) {F G : (I → Choice) → ℝ}
    (h : ∀ q ∈ outcomes t u, F q = G q) : average n t u F = average n t u G :=
  Finset.sum_congr rfl fun q hq => congrArg (_ * ·) (h q hq)

theorem average_one (n : I → ℕ) (t u : List I) : average n t u (fun _ => 1) = 1 := by
  simp only [average,outcomes,mul_one,← Finset.prod_univ_sum,weight_sum,Finset.prod_const_one]

theorem average_add (n : I → ℕ) (t u : List I) (F G : (I → Choice) → ℝ) :
    average n t u (fun q => F q + G q) = average n t u F + average n t u G := by
  simp only [average,mul_add,Finset.sum_add_distrib]

theorem average_mul (n : I → ℕ) (t u : List I) (k : ℝ) (F : (I → Choice) → ℝ) :
    average n t u (fun q => k * F q) = k * average n t u F := by
  unfold average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_sum {J : Type} (n : I → ℕ) (t u : List I) (D : Finset J)
    (F : J → (I → Choice) → ℝ) :
    average n t u (fun q => ∑ i ∈ D, F i q) = ∑ i ∈ D, average n t u (F i) := by
  simp only [average,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_product (n : I → ℕ) (t u : List I) (D : Finset I)
    (F : I → Choice → ℝ) :
    average n t u (fun q => ∏ x ∈ D, F x (q x)) =
      ∏ x ∈ D, ∑ z ∈ choices t u x, weight n t u x z * F x z := by
  let g (x : I) (z : Choice) := weight n t u x z * if x ∈ D then F x z else 1
  have he (x : I) : (∑ z ∈ choices t u x, g x z) =
      if x ∈ D then ∑ z ∈ choices t u x, weight n t u x z * F x z else 1 := by
    by_cases h : x ∈ D <;> simp [g,h,weight_sum]
  have h := Finset.prod_univ_sum (choices t u) g
  simp_rw [he] at h
  simp only [Finset.prod_ite_mem,Finset.univ_inter] at h
  rw [h]
  simp only [g,Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter,average,outcomes]

theorem average_hit (n : I → ℕ) (t u : List I) (x : I) :
    average n t u (fun q => if q x ≠ none then 1 else 0) =
      chance (n x) * ((t.count x:ℝ) * u.count x) := by
  simpa only [Finset.prod_singleton,weight_hit] using
    average_product n t u {x} (fun _ z => if z ≠ none then 1 else 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end
