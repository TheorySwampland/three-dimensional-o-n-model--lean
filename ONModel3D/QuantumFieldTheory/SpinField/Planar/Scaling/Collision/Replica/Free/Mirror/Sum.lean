module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

/-! Expand finite real linear combinations in the reflected form.
Each term may have its own finite support and dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory NonGaussian

variable {ν : State} {i : Fin 3} {k : ℤ} {F G : Pair → ℂ}
  {J : Type*} {S : Set Site}

theorem form_sum_left (ν : State) (i : Fin 3) (k : ℤ)
    (s : Finset J) (H : J → Pair → ℂ) (hH : ∀ a ∈ s, Continuous (H a)) (hG : Continuous G) :
    form ν i k (fun z => ∑ a ∈ s, H a z) G = ∑ a ∈ s, form ν i k (H a) G := by
  simp only [form, map_sum, Finset.sum_mul, Complex.re_sum]
  exact integral_finsetSum _ fun a ha => integrable_form ν i k (hH a ha) hG

theorem form_sum_right (ν : State) (i : Fin 3) (k : ℤ) (hF : Continuous F)
    (s : Finset J) (H : J → Pair → ℂ) (hH : ∀ a ∈ s, Continuous (H a)) :
    form ν i k F (fun z => ∑ a ∈ s, H a z) = ∑ a ∈ s, form ν i k F (H a) := by
  simp only [form, Finset.mul_sum, Complex.re_sum]
  exact integral_finsetSum _ fun a ha => integrable_form ν i k hF (hH a ha)

theorem form_sum_smul_self (ν : State) (i : Fin 3) (k : ℤ) (s : Finset J)
    (c : J → ℝ) (H : J → Pair → ℂ) (hH : ∀ a ∈ s, Continuous (H a)) :
    form ν i k (fun z => ∑ a ∈ s, c a • H a z) (fun z => ∑ a ∈ s, c a • H a z) =
      ∑ a ∈ s, ∑ b ∈ s, c a * c b * form ν i k (H a) (H b) := by
  have hc (a) (ha : a ∈ s) : Continuous (fun z => c a • H a z) :=
    (continuous_const_smul _).comp (hH a ha)
  rw [form_sum_left ν i k s _ hc (continuous_finsetSum _ hc)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [form_sum_right ν i k (hc a ha) s _ hc]
  exact Finset.sum_congr rfl fun b _ => by rw [form_smul_left, form_smul_right, mul_assoc]

private theorem cauchy_sub_sum_of (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ {U V : Pair → ℂ}, Local S U → Local S V →
      form ν i k U V ^ 2 ≤ form ν i k U U * form ν i k V V)
    (hF : Local S F) (hG : Local S G) (s : Finset J) (c : J → ℝ) (H : J → Pair → ℂ)
    (hH : ∀ a ∈ s, Local S (H a)) :
    (∑ a ∈ s, c a * (form ν i k F (H a) - form ν i k G (H a))) ^ 2 ≤
      (form ν i k F F - 2 * form ν i k F G + form ν i k G G) *
        ∑ a ∈ s, ∑ b ∈ s, c a * c b * form ν i k (H a) (H b) := by
  have hc (a) (ha : a ∈ s) := (hH a ha).smul (c a)
  have hd := hF.sub hG
  have he := h hd (Local.sum s _ hc)
  rw [form_sub_self hν i k hF.continuous hG.continuous,
    form_sum_smul_self ν i k s c H (fun a ha => (hH a ha).continuous),
    form_sum_right ν i k hd.continuous s _ (fun a ha => (hc a ha).continuous)] at he
  refine le_trans (le_of_eq (congrArg (· ^ 2) ?_)) he
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [form_smul_right, form_sub_left ν i k hF.continuous hG.continuous (hH a ha).continuous]

/-- Replace one end against an arbitrary real linear combination of
readings, using only the entries of the reflected form. -/
theorem cauchy_sub_sum (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | k ≤ 2 * x i} F) (hG : Local {x | k ≤ 2 * x i} G)
    (s : Finset J) (c : J → ℝ) (H : J → Pair → ℂ)
    (hH : ∀ a ∈ s, Local {x | k ≤ 2 * x i} (H a)) :
    (∑ a ∈ s, c a * (form ν i k F (H a) - form ν i k G (H a))) ^ 2 ≤
      (form ν i k F F - 2 * form ν i k F G + form ν i k G G) *
        ∑ a ∈ s, ∑ b ∈ s, c a * c b * form ν i k (H a) (H b) :=
  cauchy_sub_sum_of hν (fun u v => cauchy hν u v) hF hG s c H hH

theorem cauchy_sub_sum_below (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | 2 * x i ≤ k} F) (hG : Local {x | 2 * x i ≤ k} G)
    (s : Finset J) (c : J → ℝ) (H : J → Pair → ℂ)
    (hH : ∀ a ∈ s, Local {x | 2 * x i ≤ k} (H a)) :
    (∑ a ∈ s, c a * (form ν i k F (H a) - form ν i k G (H a))) ^ 2 ≤
      (form ν i k F F - 2 * form ν i k F G + form ν i k G G) *
        ∑ a ∈ s, ∑ b ∈ s, c a * c b * form ν i k (H a) (H b) :=
  cauchy_sub_sum_of hν (fun u v => cauchy_below hν u v) hF hG s c H hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
