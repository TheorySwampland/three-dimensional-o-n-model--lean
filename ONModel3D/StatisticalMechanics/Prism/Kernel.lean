module

public import ONModel3D.StatisticalMechanics.FiniteVolume
public import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The interlayer kernel in prism/layer.md, lines 31–47 and 66–68.
The single-spin argument of BondTransform applies to the full pattern
using the coordinates indexed by a site and a spin component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {S : Finset Site} {β : ℝ}

def coordinate (N : ℕ+) (S : Finset Site) (i : ↥S × Fin N) : C(Pattern N S, ℝ) :=
  (spinCoordinate N i.2).comp ⟨fun x => x i.1, continuous_apply i.1⟩

theorem coordinate_separates (N : ℕ+) (S : Finset Site) (x y : Pattern N S) (h : x ≠ y) :
    ∃ i, coordinate N S i x ≠ coordinate N S i y := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  obtain ⟨j, hj⟩ := spinCoordinate_separates N _ _ ha
  exact ⟨(a, j), hj⟩

def kernel (N : ℕ+) (S : Finset Site) (β : ℝ) : C(Pattern N S, C(Pattern N S, ℝ)) :=
  DotKernel.exponential β (coordinate N S)

theorem kernel_apply (β : ℝ) (x y : Pattern N S) :
    kernel N S β x y = Real.exp (β * ∑ i : ↥S, ⟪(x i).val, (y i).val⟫_ℝ) := by
  rw [kernel, DotKernel.exponential_apply, Fintype.sum_prod_type]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

theorem kernel_prod_exp (β : ℝ) (x y : Pattern N S) :
    kernel N S β x y = ∏ i : ↥S, Real.exp (β * ⟪(x i).val, (y i).val⟫_ℝ) := by
  rw [kernel_apply, Finset.mul_sum, Real.exp_sum]

theorem kernel_prod (β : ℝ) (x y : Pattern N S) :
    kernel N S β x y = ∏ i : ↥S, bondKernel N β (x i) (y i) := by
  simp only [kernel_prod_exp, bondKernel_apply]

theorem kernel_pos (β : ℝ) (x y : Pattern N S) : 0 < kernel N S β x y := by
  rw [kernel_apply]
  exact Real.exp_pos _

theorem kernel_symm (β : ℝ) (x y : Pattern N S) :
    kernel N S β x y = kernel N S β y x := by
  rw [kernel_apply, kernel_apply]
  exact congrArg (fun t => Real.exp (β * t)) (Finset.sum_congr rfl fun _ _ => real_inner_comm _ _)

theorem integrable_kernel (β : ℝ) (f : C(Pattern N S, ℝ)) :
    Integrable (fun x => f x • kernel N S β x) (reference N S) :=
  (f.continuous.smul (kernel N S β).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def transform (N : ℕ+) (S : Finset Site) (β : ℝ) :
    C(Pattern N S, ℝ) →ₗ[ℝ] C(Pattern N S, ℝ) where
  toFun f := ∫ x, f x • kernel N S β x ∂reference N S
  map_add' f g := by
    simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable_kernel β f) (integrable_kernel β g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_assoc, RingHom.id_apply, integral_smul]

theorem transform_apply (β : ℝ) (f : C(Pattern N S, ℝ)) (y : Pattern N S) :
    transform N S β f y = ∫ x, f x * kernel N S β x y ∂reference N S := by
  change (∫ x, f x • kernel N S β x ∂reference N S) y = _
  rw [ContinuousMap.integral_apply (integrable_kernel β f)]
  rfl

theorem denseRange_transform (N : ℕ+) (S : Finset Site) (hβ : 0 < β) :
    DenseRange (transform N S β) := by
  have : (reference N S).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥S => sphereLaw N)
  apply denseRange_of_zero_annihilator
  intro L h
  apply DotKernel.eq_zero_of_exp hβ (coordinate_separates N S)
  let g : C(Pattern N S, ℝ) :=
    ⟨fun x => L (kernel N S β x), L.continuous.comp (kernel N S β).continuous⟩
  have hz : (∫ x, g x * g x ∂reference N S) = 0 := by
    have he := (L.integral_comp_comm (integrable_kernel β g)).trans (h g)
    simp only [map_smul, smul_eq_mul] at he
    exact he
  intro x
  change g x = 0
  by_contra hn
  have hc := g.continuous.mul g.continuous
  exact (integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => mul_self_nonneg _) (mul_ne_zero hn hn)).ne' hz

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
