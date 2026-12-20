module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Partial
public import ONModel3D.StatisticalMechanics.Prism.Positive
import ONModel3D.StatisticalMechanics.PhaseDiagram.KernelSchwarz
import Mathlib.Tactic.Ring

/-! The tensor factorization in prism/layer.md, lines 31–47, on real
continuous tests. The kernel seminorm of a partial contraction is
controlled by the fixed insertion window, independently of the section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

def form (β : ℝ) (f g : C(Pattern N S,ℝ)) : ℝ :=
  ∫ x, f x * transform N S β g x ∂reference N S

theorem form_eq (β : ℝ) (f g : C(Pattern N S,ℝ)) :
    form β f g = ∫ x, f x * (∫ y, kernel N S β x y * g y ∂reference N S) ∂reference N S := by
  unfold form
  simp_rw [transform_apply]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [kernel_symm β x, mul_comm (g _) (kernel _ _ _ _ _)]

theorem form_nonneg (hβ : 0 ≤ β) (f : C(Pattern N S,ℝ)) : 0 ≤ form β f f := by
  rw [form_eq]
  exact kernel_nonneg hβ f

private theorem form_eq_integral (β : ℝ) (f g : C(Pattern N S,ℝ)) :
    form β f g = ReflectionKernel.integral (reference N S) β (coordinate N S)
      (coordinate N S) f g := by
  let L (u : C(Pattern N S,ℝ)) :=
    ReflectionKernel.functional (reference N S) u (ContinuousMap.id _)
  have he : form β f g = ReflectionKernel.pairing (L f) (L g) (kernel N S β) := by
    rw [form_eq]
    simp_rw [mul_comm (kernel _ _ _ _ _) (g _)]
    rfl
  exact he.trans (ReflectionKernel.pairing_functional (reference N S) β (coordinate N S)
    f g (ContinuousMap.id _) (ContinuousMap.id _))

theorem form_sq_le (hβ : 0 ≤ β) (f g : C(Pattern N S,ℝ)) :
    form β f g ^ 2 ≤ form β f f * form β g g := by
  simp only [form_eq_integral]
  exact ReflectionKernel.integral_sq_le (reference N S) hβ _ f g

def tensor (h : S ⊆ B) (a : C(Pattern N S,ℝ)) (u : C(Pattern N (B \ S),ℝ)) :
    C(Pattern N B,ℝ) := (a.comp (cut h)) * (u.comp (cut Finset.sdiff_subset))

theorem transform_tensor (h : S ⊆ B) (β : ℝ) (a : C(Pattern N S,ℝ))
    (u : C(Pattern N (B \ S),ℝ)) :
    transform N B β (tensor h a u) =
      tensor h (transform N S β a) (transform N (B \ S) β u) := by
  ext x
  let y := cut h x
  let z := cut (Finset.sdiff_subset : B \ S ⊆ B) x
  refine Eq.trans ?_ ((integral_cut h (a * kernel N S β y)
    (u * kernel N (B \ S) β z)).trans ?_)
  · rw [transform_apply]
    apply integral_congr_ae
    filter_upwards with t
    rw [kernel_symm β t x,kernel_split h]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [tensor, ContinuousMap.mul_apply,ContinuousMap.comp_apply,transform_apply,y,z]
    simp_rw [kernel_symm β (cut h x),kernel_symm β (cut (Finset.sdiff_subset : B \ S ⊆ B) x)]

theorem form_tensor (h : S ⊆ B) (β : ℝ) (a : C(Pattern N S,ℝ))
    (u : C(Pattern N (B \ S),ℝ)) :
    form β (tensor h a u) (tensor h a u) = form β a a * form β u u := by
  rw [form,transform_tensor]
  refine Eq.trans ?_ (integral_cut h (a * transform N S β a) (u * transform N (B \ S) β u))
  apply integral_congr_ae
  filter_upwards with x
  exact mul_mul_mul_comm _ _ _ _

theorem form_contract (h : S ⊆ B) (β : ℝ) (a : C(Pattern N S,ℝ))
    (F : C(Pattern N B,ℝ)) (u : C(Pattern N (B \ S),ℝ)) :
    form β F (tensor h a u) = form β (contract h β a F) u := by
  rw [form,transform_tensor]
  exact integral_contract h β a F (transform N (B \ S) β u)

theorem form_contract_le (h : S ⊆ B) (hβ : 0 ≤ β) (a : C(Pattern N S,ℝ))
    (F : C(Pattern N B,ℝ)) :
    form β (contract h β a F) (contract h β a F) ≤ form β a a * form β F F := by
  let u := contract h β a F
  have he := form_sq_le hβ F (tensor h a u)
  rw [form_contract,form_tensor] at he
  rcases (form_nonneg hβ u).eq_or_lt with hu | hu
  · exact hu.ge.trans (mul_nonneg (form_nonneg hβ _) (form_nonneg hβ _))
  · apply le_of_mul_le_mul_right _ hu
    exact (sq (form β u u)).ge.trans (he.trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
