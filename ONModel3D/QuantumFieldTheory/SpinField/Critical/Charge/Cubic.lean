module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Stretch

/-! The cubic step in the mixed-derivative induction. The equalities
for a symmetric trilinear coefficient array are expressed directly as
the weighted slice sum and the action of a slice on the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {a : ι → ℝ}

theorem zero_of_form_nonpos (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, 0 < a i)
    (hz : form A a a ≤ 0) : A = 0 := by
  have hrow (i) : 0 ≤ (A *ᵥ a) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (ha j).le
  ext i j
  have ht : (A *ᵥ a) i ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (ha i)
    exact (Finset.single_le_sum (f := fun k => a k * (A *ᵥ a) k)
      (fun k _ => mul_nonneg (ha k).le (hrow k)) (Finset.mem_univ i)).trans hz
  refine le_antisymm (nonpos_of_mul_nonpos_left ?_ (ha j)) (hn i j)
  exact (Finset.single_le_sum (f := fun k => A i k * a k)
    (fun k _ => mul_nonneg (hn i k) (ha k).le) (Finset.mem_univ j)).trans ht

theorem form_sum (a : ι → ℝ) (D : ι → Matrix ι ι ℝ) (x y : ι → ℝ) :
    form (∑ i, a i • D i) x y = ∑ i, a i * form (D i) x y := by
  simp only [form,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]

theorem slice_scale (hA : OnePositive A) (hn : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t^2 * form A a a ≤ c ∧
       ∀ x, c * form A x x ≤ t^2 * (form A a x)^2 := by
  by_cases h : 0 < form A a a
  · have hq : 0 < c / form A a a := div_pos hc h
    refine ⟨Real.sqrt (c / form A a a),Real.sqrt_pos.mpr hq,?_,?_⟩
    · rw [Real.sq_sqrt hq.le,div_mul_cancel₀ _ h.ne']
    · intro x
      rw [Real.sq_sqrt hq.le,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hA.le_div h x) hc.le
  · have hz := zero_of_form_nonpos hn ha (not_lt.mp h)
    subst A
    exact ⟨1,zero_lt_one,by simp [form,hc.le],by simp [form]⟩

theorem cubic_mix (D : ι → Matrix ι ι ℝ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, (D i).IsSymm) (hn : ∀ i j k, 0 ≤ D i j k)
    (hp : ∀ i, OnePositive (D i)) (hl : Linked A)
    (hm : ∀ i j, A i j = ∑ k, a k * D k i j)
    (hs : ∀ i j, (D i *ᵥ a) j = A i j) : OnePositive A := by
  have ht : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    rw [hm,hm]
    exact Finset.sum_congr rfl fun k _ => by rw [(hd k).apply i j]
  have h0 (i j) : 0 ≤ A i j := by
    rw [hm]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k).le (hn k i j)
  have hslice (i) (x : ι → ℝ) : form (D i) a x = (A *ᵥ x) i := by
    rw [form_symm (hd i),form,dotProduct_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [hs]
  have he : A = ∑ i, a i • D i := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hm]
  choose s hspos hsbound hle using fun i => slice_scale (hp i) (hn i) ha (ha i)
  refine onePositive_of_weighted_bound hl ht h0 hspos ha ?_ ?_
  · intro i
    rw [← hslice]
    exact hsbound i
  · intro x
    calc
      form A x x = ∑ i, a i * form (D i) x x := by rw [he,form_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [← hslice]; exact hle i x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
