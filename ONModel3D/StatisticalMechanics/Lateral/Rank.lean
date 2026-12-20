module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Tensor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The antisymmetric insertion of ising-ii/lateral.md, lines 16–24.
A contraction on the observed sites followed by a tensor insertion
acts on the kernel form with a bound independent of the section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

theorem form_symm (β : ℝ) (F G : C(Pattern N B,ℝ)) : form β F G = form β G F := by
  have hc : Continuous (fun p : Pattern N B × Pattern N B =>
      F p.1 * (kernel N B β p.1 p.2 * G p.2)) :=
    (F.continuous.comp continuous_fst).mul
      ((((kernel N B β).continuous.comp continuous_fst).eval continuous_snd).mul
        (G.continuous.comp continuous_snd))
  simp only [form_eq, ← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_symm β x y]
  ac_rfl

private theorem integrable_form (β : ℝ) (F G : C(Pattern N B,ℝ)) :
    Integrable (fun x => F x * transform N B β G x) (reference N B) :=
  (F.continuous.mul (transform N B β G).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem form_add_left (β : ℝ) (F G H : C(Pattern N B,ℝ)) :
    form β (F + G) H = form β F H + form β G H := by
  simp only [form, ContinuousMap.add_apply, add_mul]
  exact integral_add (integrable_form β F H) (integrable_form β G H)

theorem form_add_right (β : ℝ) (F G H : C(Pattern N B,ℝ)) :
    form β F (G + H) = form β F G + form β F H := by
  rw [form_symm β F, form_add_left, form_symm β G F, form_symm β H F]

theorem form_sub_left (β : ℝ) (F G H : C(Pattern N B,ℝ)) :
    form β (F - G) H = form β F H - form β G H := by
  simp only [form, ContinuousMap.sub_apply, sub_mul]
  exact integral_sub (integrable_form β F H) (integrable_form β G H)

theorem form_sub_right (β : ℝ) (F G H : C(Pattern N B,ℝ)) :
    form β F (G - H) = form β F G - form β F H := by
  rw [form_symm β F, form_sub_left, form_symm β G F, form_symm β H F]

theorem form_smul_left (β t : ℝ) (F G : C(Pattern N B,ℝ)) :
    form β (t • F) G = t * form β F G := by
  simp only [form, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem form_smul_right (β t : ℝ) (F G : C(Pattern N B,ℝ)) :
    form β F (t • G) = t * form β F G := by
  rw [form_symm β F, form_smul_left, form_symm β G F]

def rank (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (F : C(Pattern N B,ℝ)) :
    C(Pattern N B,ℝ) := tensor h a (contract h β d F)

theorem form_rank (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (F G : C(Pattern N B,ℝ)) :
    form β F (rank h β a d G) = form β (contract h β a F) (contract h β d G) :=
  form_contract h β a F _

theorem form_rank_le (h : S ⊆ B) (hβ : 0 ≤ β) (a d : C(Pattern N S,ℝ))
    (F : C(Pattern N B,ℝ)) :
    form β (rank h β a d F) (rank h β a d F) ≤ form β a a * form β d d * form β F F := by
  rw [rank, form_tensor, mul_assoc]
  exact mul_le_mul_of_nonneg_left (form_contract_le h hβ d F) (form_nonneg hβ a)

def skew (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (F : C(Pattern N B,ℝ)) :
    C(Pattern N B,ℝ) := rank h β a d F - rank h β d a F

theorem form_skew (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (F G : C(Pattern N B,ℝ)) :
    form β F (skew h β a d G) =
      form β (contract h β a F) (contract h β d G) -
        form β (contract h β d F) (contract h β a G) := by
  rw [skew, form_sub_right, form_rank, form_rank]

theorem form_skew_self (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (F : C(Pattern N B,ℝ)) :
    form β F (skew h β a d F) = 0 := by
  rw [form_skew, form_symm β (contract h β a F), sub_self]

theorem form_sub_le (hβ : 0 ≤ β) (F G : C(Pattern N B,ℝ)) :
    form β (F - G) (F - G) ≤ 2 * form β F F + 2 * form β G G := by
  refine (le_add_of_nonneg_right (form_nonneg hβ (F + G))).trans_eq ?_
  simp only [form_add_left, form_add_right, form_sub_left, form_sub_right]
  ring

theorem form_skew_le (h : S ⊆ B) (hβ : 0 ≤ β) (a d : C(Pattern N S,ℝ))
    (t : ℝ) (F : C(Pattern N B,ℝ)) :
    form β (F + t • skew h β a d F) (F + t • skew h β a d F) ≤
      (1 + 4 * form β a a * form β d d * t ^ 2) * form β F F := by
  have hu : form β (skew h β a d F) (skew h β a d F) ≤
      4 * form β a a * form β d d * form β F F := by
    refine (form_sub_le hβ _ _).trans ?_
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (form_rank_le h hβ a d F) (zero_le_two : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (form_rank_le h hβ d a F) zero_le_two)).trans_eq (by ring)
  calc
    _ = form β F F + t ^ 2 * form β (skew h β a d F) (skew h β a d F) := by
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
        form_symm β (skew h β a d F) F, form_skew_self]
      ring
    _ ≤ form β F F + t ^ 2 * (4 * form β a a * form β d d * form β F F) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hu (sq_nonneg t)) _
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end
