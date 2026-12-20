module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Tensor
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Domination
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Position
public import ONModel3D.StatisticalMechanics.Prism.Insertion
import Mathlib.Tactic.FieldSimp

/-! The constant in prism/layer.md, lines 31–47, depends only on the
window and its two tests. No inverse of an interlayer operator is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

theorem spin_pairing (hβ : 0 ≤ β) (f g : C(Pattern N B,ℝ)) :
    (spin N B hβ).pairing f ((spin N B hβ).evolve g) =
      form β (f * endWeight N B β) (g * endWeight N B β) := by
  rw [form_eq,Transfer.pairing]
  simp only [Transfer.evolve_apply,spin_T,spin_ρ,ContinuousMap.mul_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ac_rfl

private theorem transform_contract (h : S ⊆ B) (β : ℝ) (d : C(Pattern N S,ℝ))
    (G : C(Pattern N B,ℝ)) (x : Pattern N (B \ S)) :
    transform N (B \ S) β (contract h β d G) x = ∫ y,
      G y * (transform N S β d (cut h y) * kernel N (B \ S) β x (cut Finset.sdiff_subset y))
        ∂reference N B := by
  rw [integral_contract h β d G (kernel N (B \ S) β x),transform_apply]
  simp_rw [kernel_symm β x]

theorem observable_contract (h : S ⊆ B) (hβ : 0 ≤ β) (a d : C(Pattern N S,ℝ))
    (f g : C(Pattern N B,ℝ)) :
    (spin N B hβ).observable (liftTest h (insertion β a d)) f g =
      form β (contract h β a (f * endWeight N B β)) (contract h β d (g * endWeight N B β)) := by
  rw [Transfer.observable_apply,form,← integral_contract h β a (f * endWeight N B β)
    (transform N (B \ S) β (contract h β d (g * endWeight N B β)))]
  simp only [spin_ρ,transform_contract,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [liftTest_apply,insertion_apply,spin_T,kernel_split h]
  simp only [ContinuousMap.mul_apply]
  have hp := (kernel_pos β (cut h x) (cut h y)).ne'
  field_simp

def windowBound (β : ℝ) (a d : C(Pattern N S,ℝ)) : ℝ :=
  Real.sqrt (form β a a) * Real.sqrt (form β d d)

theorem dominated_insertion (h : S ⊆ B) (hβ : 0 ≤ β) (a d : C(Pattern N S,ℝ)) :
    Dominated (spin N B hβ) (liftTest h (insertion β a d)) (windowBound β a d) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun f g => ?_⟩
  rw [observable_contract h hβ,spin_pairing,spin_pairing,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  let F := f * endWeight N B β
  let G := g * endWeight N B β
  have hu := form_contract_le h hβ a F
  have hv := form_contract_le h hβ d G
  refine (Real.sqrt_le_sqrt ((form_sq_le hβ _ _).trans
    (mul_le_mul hu hv (form_nonneg hβ _) (mul_nonneg (form_nonneg hβ _) (form_nonneg hβ _))))).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (form_nonneg hβ a) (form_nonneg hβ F)),
    Real.sqrt_mul (form_nonneg hβ a),Real.sqrt_mul (form_nonneg hβ d)]
  unfold windowBound F G
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
