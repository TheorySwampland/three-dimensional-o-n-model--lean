module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Strict positivity from the observed magnetic words. An insertion
vector is tested only against the finitely many words of the selected
detector. Normalization of its first variations gives a left inverse
and hence a positive pullback of the reflection inner product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Filter Module MvPowerSeries
open scoped Topology RealInnerProductSpace

variable {A ι X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ X} {D : Detector A X}
    {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Experiment

variable [DecidableEq ι] (h : Experiment K b D p q) (v : ι → Y)
    (word : (↥D.sites → A) → Y)

def Normalized : Prop :=
  ∀ i j : ι, Tendsto (fun s => h.weight (Finsupp.single j 1) s
    (fun a => b.repr (D.read (h.law s a)) i)) h.l (𝓝 (if j = i then 1 else 0))

def Tested : Prop :=
  ∀ x j, Tendsto (fun s => h.weight (Finsupp.single j 1) s
    (fun a => frequency (h.law s a) ⟨D.sites,x⟩)) h.l (𝓝 ⟪word x,v j⟫)

theorem dual_word (ha : h.Normalized) (ht : h.Tested v word) (i j : ι) :
    (∑ x, b.repr (D.test x) i • innerₗ Y (word x) : Dual ℝ Y) (v j) =
      if j = i then 1 else 0 := by
  let := h.nonempty
  have hw (x) := tendsto_nhds_unique (h.before ⟨D.sites,x⟩ (Finsupp.single j 1)) (ht x j)
  have he := tendsto_nhds_unique (h.before.column b D i (Finsupp.single j 1)) (ha i j)
  rw [← he,column_apply,map_sum]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,innerₗ_apply_apply,smul_eq_mul,
    ← c_eq_algebraMap,coeff_mul_C,hw]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem injective (ha : h.Normalized) (ht : h.Tested v word) :
    Function.Injective (b.constr ℝ v) := by
  let L := fun i => (∑ x, b.repr (D.test x) i • innerₗ Y (word x) : Dual ℝ Y)
  have he (i) : (L i).comp (b.constr ℝ v) = b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,b.constr_basis]
    exact (h.dual_word v word ha ht i j).trans (b.repr_self_apply j i).symm
  intro x y hxy
  apply b.repr.injective
  ext i
  change b.coord i x = b.coord i y
  rw [← he,LinearMap.comp_apply,LinearMap.comp_apply,hxy]

variable [FiniteDimensional ℝ X]

theorem reflect (ha : h.Normalized) (ht : h.Tested v word) :
    ∃ G : X →L[ℝ] X →L[ℝ] ℝ, (∀ u : X, u ≠ 0 → 0 < G u u) ∧
      ∀ i j, G (b j) (b i) = ⟪v i,v j⟫ := by
  let J := (b.constr ℝ v).toContinuousLinearMap
  let B : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  refine ⟨(B.precompL X J).comp J,?_,?_⟩
  · intro u hu
    change 0 < ⟪J u,J u⟫
    exact real_inner_self_pos.mpr fun hz =>
      hu (h.injective v word ha ht (hz.trans (map_zero J).symm))
  intro i j
  change ⟪(b.constr ℝ v) (b i),(b.constr ℝ v) (b j)⟫ = _
  rw [b.constr_basis,b.constr_basis]

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
