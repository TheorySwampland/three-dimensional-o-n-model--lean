module

public import ONModel3D.StatisticalMechanics.DotKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.Separation

/-! The integral operator of a single ferromagnetic bond has uniformly
dense range on continuous tests of a unit spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem denseRange_of_zero_annihilator {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F)
    (h : ∀ L : F →L[ℝ] ℝ, (∀ x, L (T x) = 0) → L = 0) : DenseRange T := by
  intro y
  by_contra hnot
  obtain ⟨L,c,hc,hy⟩ := geometric_hahn_banach_closed_point
    (LinearMap.range T).convex.closure isClosed_closure hnot
  have he : L = 0 := by
    apply h
    intro x
    by_contra hn
    have ht := hc (T ((c / L (T x)) • x)) (subset_closure (LinearMap.mem_range_self T _))
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at ht
    exact lt_irrefl _ ht
  have hz := hc 0 (subset_closure (LinearMap.range T).zero_mem)
  rw [map_zero] at hz
  rw [he, zero_apply] at hy
  exact (not_lt_of_ge hz.le) hy

instance sphereLaw_openPos (N : ℕ+) : (sphereLaw N).IsOpenPosMeasure := by
  let ρ := (volume : Measure (SpinSpace N)).toSphere
  exact Measure.isOpenPosMeasure_smul ρ (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ Set.univ))

def spinCoordinate (N : ℕ+) (i : Fin N) : C(Spin N,ℝ) :=
  ⟨fun x => x.val i, (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp continuous_subtypeVal⟩

theorem spinCoordinate_separates (N : ℕ+) (x y : Spin N) (h : x ≠ y) :
    ∃ i, spinCoordinate N i x ≠ spinCoordinate N i y := by
  by_contra! he
  exact h (Subtype.ext (PiLp.ext he))

def bondKernel (N : ℕ+) (β : ℝ) : C(Spin N,C(Spin N,ℝ)) :=
  DotKernel.exponential β (spinCoordinate N)

theorem bondKernel_apply (β : ℝ) (x y : Spin N) :
    bondKernel N β x y = Real.exp (β * ⟪x.val,y.val⟫_ℝ) := by
  rw [bondKernel, DotKernel.exponential_apply, PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

theorem integrable_bondKernel (β : ℝ) (f : C(Spin N,ℝ)) :
    Integrable (fun x => f x • bondKernel N β x) (sphereLaw N) :=
  (f.continuous.smul (bondKernel N β).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def bondTransform (N : ℕ+) (β : ℝ) : C(Spin N,ℝ) →ₗ[ℝ] C(Spin N,ℝ) where
  toFun f := ∫ x, f x • bondKernel N β x ∂sphereLaw N
  map_add' f g := by
    simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable_bondKernel β f) (integrable_bondKernel β g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_assoc, RingHom.id_apply, integral_smul]

theorem bondTransform_apply (β : ℝ) (f : C(Spin N,ℝ)) (y : Spin N) :
    bondTransform N β f y = ∫ x, f x * Real.exp (β * ⟪x.val,y.val⟫_ℝ) ∂sphereLaw N := by
  change (∫ x, f x • bondKernel N β x ∂sphereLaw N) y = _
  rw [ContinuousMap.integral_apply (integrable_bondKernel β f)]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, bondKernel_apply]

theorem denseRange_bondTransform (N : ℕ+) (hβ : 0 < β) : DenseRange (bondTransform N β) := by
  apply denseRange_of_zero_annihilator
  intro L h
  apply DotKernel.eq_zero_of_exp hβ (spinCoordinate_separates N)
  let g : C(Spin N,ℝ) := ⟨fun x => L (bondKernel N β x),
    L.continuous.comp (bondKernel N β).continuous⟩
  have hz : (∫ x, g x * g x ∂sphereLaw N) = 0 := by
    have he := (L.integral_comp_comm (integrable_bondKernel β g)).trans (h g)
    simp only [map_smul, smul_eq_mul] at he
    exact he
  intro x
  change g x = 0
  by_contra hn
  have hc := g.continuous.mul g.continuous
  exact (integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => mul_self_nonneg _) (mul_ne_zero hn hn)).ne' hz

end QFTModel.ONModel3D.StatisticalMechanics
end
