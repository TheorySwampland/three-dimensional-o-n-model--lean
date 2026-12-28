module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Products supported in the lattice half-space

The support radius is independent of the mesh. A word of length zero
is covered by the same construction, with empty support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

variable (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)

def width : ℕ := max (D.base .diagonal).val (D.base .shear).val

theorem continuous_reading (a : Spacing) (k : ℕ) (l : Fin 2 ⊕ Tensor) :
    Continuous (reading Δ B z D a k (referenceSlot l)) := by
  cases l with
  | inl i =>
    have hc : Continuous (fun σ : SpinConfiguration 2 => (σ 0).val) :=
      (continuous_apply 0).subtypeVal
    exact continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hc)
  | inr A =>
    exact readTensor_continuous Δ B z D a k (Splitting.symmetricPart A) (fun _ => .reference)

theorem reading_local (a : Spacing) (k : ℕ) (l : Fin 2 ⊕ Tensor) :
    DependsOn (reading Δ B z D a k (referenceSlot l)) (box (width D) : Set Site) := by
  cases l with
  | inl i =>
    intro σ τ h
    have h₀ : (0 : Site) ∈ box (width D) := by simp [box, Fintype.mem_piFinset]
    simp only [reading, referenceSlot, h 0 h₀]
  | inr A =>
    let A' := Splitting.symmetricPart A
    change DependsOn
      (multiplier D a .diagonal • template Δ B z (D.base .diagonal) (component A' .diagonal) +
      multiplier D a .shear • template Δ B z (D.base .shear) (component A' .shear))
      (box (width D) : Set Site)
    exact dependsOn_box_combination (template_dependsOn ..) (template_dependsOn ..) _ _

theorem reading_reflect (a : Spacing) (k : ℕ) (l : Fin 2 ⊕ Tensor) (σ : SpinConfiguration 2) :
    reading Δ B z D a k (referenceSlot l) (σ ∘ axisReflection 0 0) =
      reading Δ B z D a k (referenceSlot (transform frame l)) σ := by
  cases l with
  | inl i =>
    have he : axisReflection 0 0 0 = 0 := by
      funext j
      by_cases h : j = 0 <;> simp [axisReflection, h]
    simp only [reading, referenceSlot, transform, Function.comp_apply, he]
  | inr A => exact readTensor_reflect Δ B z D a k A (fun _ => .reference) σ

/-- The product of the reference readings on the reciprocal mesh. -/
def product (k : ℕ) (w : PositiveWord 2 (Fin 2)) : Observable :=
  fun σ => ∏ i, reading Δ B z D (integerMesh k) k (referenceSlot (w.label i))
    (QFTInfra.Lattice.MaximalCorrelation.translate (meshSite k (w.point i)) σ)

/-- Finite support of the whole word, retaining both reference radii. -/
def sites (k : ℕ) (w : PositiveWord 2 (Fin 2)) : Finset Site :=
  Finset.univ.biUnion fun i => (box (width D)).image fun x => meshSite k (w.point i) + x

theorem continuous_product (k : ℕ) (w : PositiveWord 2 (Fin 2)) :
    Continuous (product Δ B z D k w) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_reading Δ B z D _ _ _).comp
      (continuous_pi fun x => continuous_apply (meshSite k (w.point i) + x))

theorem product_local (k : ℕ) (w : PositiveWord 2 (Fin 2)) :
    DependsOn (product Δ B z D k w) (sites D k w : Set Site) := by
  intro σ τ hs
  refine Finset.prod_congr rfl fun i hi => reading_local Δ B z D _ _ _ fun x hx => ?_
  exact hs (meshSite k (w.point i) + x)
    (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)

/-- A lattice representative of a strictly positive-time point eventually
clears any prescribed finite stencil. -/
theorem eventually_clear (r : ℕ) {y : Point 2} (hy : 0 < y 0) :
    ∀ᶠ k in atTop, (r : ℤ) < meshSite k y 0 := by
  have h := integerMesh_vanishing.mul_const (r : ℝ)
  rw [zero_mul] at h
  have ht := tendsto_pi_nhds.mp (tendsto_meshSite y) 0
  filter_upwards [h.eventually_lt ht hy] with k hk
  change (integerMesh k).val * (r : ℝ) <
    (integerMesh k).val * (meshSite k y 0 : ℝ) at hk
  have hl := lt_of_mul_lt_mul_left hk (show 0 ≤ (integerMesh k).val from (integerMesh k).property.le)
  exact_mod_cast hl

theorem sites_positive (w : PositiveWord 2 (Fin 2)) :
    ∀ᶠ k in atTop, ∀ x ∈ sites D k w, 0 < x 0 := by
  have hs : ∀ᶠ k in atTop, ∀ i, (width D : ℤ) < meshSite k (w.point i) 0 :=
    eventually_all.mpr fun i => eventually_clear (width D) (w.positive i)
  filter_upwards [hs] with k hk x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ht₀, _⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ht 0)
  rw [Pi.add_apply]
  linarith [hk i]

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
