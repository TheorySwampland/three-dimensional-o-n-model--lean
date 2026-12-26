module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Triangle

/-! A finite convex sequence as a sum of triangular sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

theorem triangle_expand (r : ℕ → ℝ) (h : n ≤ m) :
    r n = r m + (r m - r (m+1))*((m-n : ℕ) : ℝ) +
      ∑ i ∈ Finset.range m, (r i + r (i+2) - 2 * r (i+1)) * ((i+1-n : ℕ) : ℝ) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero,mul_zero, add_zero]
    rw [Finset.sum_eq_zero,add_zero]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Nat.sub_eq_zero_of_le hi',Nat.cast_zero,mul_zero]
  | succ m h ih =>
    rw [Finset.sum_range_succ, show m+1-n=m-n+1 by omega, Nat.cast_add,Nat.cast_one]
    linarith only [ih]

theorem form_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ℕ →₀ ℝ) :
    form (fun n => ∑ i ∈ s, f i n) a = ∑ i ∈ s, form (f i) a := by
  simp only [form_eq,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem form_const_mul (r : ℕ → ℝ) (c : ℝ) (a : ℕ →₀ ℝ) :
    form (fun n => c*r n) a = c * form r a := by
  rw [form_eq, form_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem form_add (r s : ℕ → ℝ) (a : ℕ →₀ ℝ) :
    form (fun n => r n + s n) a = form r a + form s a := by
  simp only [form_eq,mul_add,Finset.sum_add_distrib]

theorem form_const (a : ℕ →₀ ℝ) (c : ℝ) :
    form (fun _ => c) a = c * wave a 0 := by
  rw [wave_eq, form_eq, form_eq]
  simp only [mul_zero,Real.cos_zero,mul_one,← Finset.sum_mul,mul_comm c]

theorem convex_decreasing {r : ℕ → ℝ} (hc : ∀ i, 2 * r (i+1) ≤ r i + r (i+2))
    (hb : ∀ i, r i ≤ r 0) (n : ℕ) : r (n+1) ≤ r n := by
  have h (i : ℕ) : r (n+1)-r n ≤ r (n+i+1)-r (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      change r (n+1)-r n ≤ r (n+i+2)-r (n+i+1)
      linarith only [ih,hc (n+i)]
  have he (i : ℕ) : (i : ℝ) * (r (n+1)-r n) ≤ r (n+i) - r n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      change (i : ℝ) * (r (n+1)-r n) + (r (n+1)-r n) ≤ r (n+i+1) - r n
      exact (add_le_add ih (h i)).trans_eq (by ring)
  by_contra! hn
  obtain ⟨i,hi⟩ := exists_nat_gt ((r 0-r n)/(r (n+1)-r n))
  linarith only [(div_lt_iff₀ (sub_pos.mpr hn)).mp hi, he i, hb (n+i)]

theorem form_nonneg (ha : ∀ θ, 0 ≤ wave a θ) {r : ℕ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 2 * r (i+1) ≤ r i + r (i+2))
    (hb : ∀ i, r i ≤ r 0) : 0 ≤ form r a := by
  let m := a.support.sup id
  have he : form r a = form (fun n => r m + (r m-r (m+1))*((m-n : ℕ) : ℝ) +
      ∑ i ∈ Finset.range m, (r i + r (i+2) - 2 * r (i+1)) * ((i+1-n : ℕ) : ℝ)) a := by
    rw [form_eq,form_eq]
    exact Finset.sum_congr rfl fun n hn =>
      congrArg (a n * ·) (triangle_expand r (show n ≤ m from Finset.le_sup (f := id) hn))
  rw [he, form_add, form_add, form_const, form_const_mul, form_sum]
  refine add_nonneg (add_nonneg (mul_nonneg (hr m) (ha 0))
    (mul_nonneg (sub_nonneg.mpr (convex_decreasing hc hb m)) (triangle_nonneg ha m))) ?_
  exact Finset.sum_nonneg fun i _ => by
    rw [form_const_mul]
    exact mul_nonneg (sub_nonneg.mpr (hc i)) (triangle_nonneg ha (i+1))

theorem moment_nonneg (hβ : 0 ≤ β) (ha : ∀ θ, 0 ≤ wave a θ) (f : C(Layer N L, ℝ)) :
    0 ≤ form (Stationary.moment β f) a := by
  refine form_nonneg ha (Stationary.moment_nonneg hβ f) (Stationary.moment_convex hβ f) ?_
  intro i
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have hi := (Stationary.increment β (Nat.succ_pos i) f).symm
    have he := integral_nonneg (μ := Stationary.pair N L β (i+1))
      (f := fun z => (f z.1 - f z.2)^2) (fun z => sq_nonneg _)
    linarith only [hi, he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
