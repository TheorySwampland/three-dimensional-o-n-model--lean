module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Reference.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Row

/-!
# Reference words along every vanishing mesh

Pass to the reciprocal integer spacing at the same rounded resolution.
The two cubic factors cancel exactly, even before their limits are
known. The magnetic unit ratio tends to one by the two-point law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

open NonGaussian (betaChi)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n} {a : ℕ → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- Ratio of readings at equal rounded resolution. -/
def referenceRatio (z : Spacing → Spacing) (a b : Spacing) : Fin 2 ⊕ Tensor → ℝ
  | .inl _ => (z a).val / (z b).val
  | .inr _ => (b.val / a.val) ^ 3

private theorem multiplier_equal_resolution (D : Calibration) {a b : Spacing}
    (he : resolution a = resolution b) (c : Part) :
    multiplier D a c = (b.val / a.val) ^ 3 * multiplier D b c := by
  rw [multiplier, multiplier, he, div_eq_mul_inv b.val, mul_pow,
    mul_comm (b.val ^ 3), mul_assoc, ← mul_div_assoc, mul_neg,
    ← mul_pow, mul_inv_cancel₀ b.property.ne', one_pow, ← mul_div_assoc, mul_neg_one]

private theorem reading_equal_resolution (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) {a b : Spacing} (he : resolution a = resolution b)
    (l : Fin 2 ⊕ Tensor) (k : ℕ) :
    reading Δ B z D a k (referenceSlot l) =
      referenceRatio z a b l • reading Δ B z D b k (referenceSlot l) := by
  cases l with
  | inl i =>
    funext σ
    simp only [referenceSlot, reading, referenceRatio, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, div_mul_cancel₀ _ (z b).property.ne']
  | inr A =>
    simp only [referenceSlot, reading, referenceRatio, readTensor, readPart,
      multiplier_equal_resolution D he, mul_smul, smul_add]

theorem word_equal_resolution (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) {a b : Spacing}
    (he : resolution a = resolution b) (l : Fin n → Fin 2 ⊕ Tensor)
    (k j : ℕ) (x : Fin n → Site) :
    word ν Δ B z D a k (referenceSlot ∘ l) x =
      (∏ i, referenceRatio z a b (l i)) * word ν Δ B z D b j (referenceSlot ∘ l) x := by
  rw [Stencil.reference_word_time ν Δ B z D b l j k]
  simp only [word, Function.comp_apply, reading_equal_resolution Δ B z D he,
    Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, integral_const_mul]

theorem tendsto_referenceRatio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (l : Fin 2 ⊕ Tensor) :
    Tendsto (fun k => referenceRatio z (a k) (integerMesh (reciprocalIndex (a k))) l)
      atTop (𝓝 1) := by
  cases l with
  | inl i =>
    have hvan : Vanishing (integerMesh ∘ reciprocalIndex ∘ a) :=
      integerMesh_vanishing.comp (tendsto_reciprocalIndex ha)
    simpa only [referenceRatio, Function.comp_apply, Real.one_rpow] using!
      tendsto_magnetic_between_meshes hν hS h hvan one_pos (tendsto_reciprocal_ratio ha)
  | inr A =>
    simpa only [referenceRatio, inv_div, inv_one, one_pow] using
      ((tendsto_reciprocal_ratio ha).inv₀ one_ne_zero).pow 3

/-- The same reference-word limit holds for arbitrary positive spacings,
including a sequence with repeated rounded resolutions. -/
theorem ReferenceValue.on_mesh (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (l : Fin n → Fin 2 ⊕ Tensor) (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => word ν Δ B z D (a k) k (referenceSlot ∘ l) (x k))
      atTop (𝓝 (G n l y)) := by
  have ht := hv.reindex l (tendsto_reciprocalIndex ha) hy (tendsto_reciprocal_centers ha hx)
  have hh := (tendsto_finsetProd Finset.univ fun i _ =>
    tendsto_referenceRatio hν hS h ha (l i)).mul ht
  rw [Finset.prod_const_one, one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [reciprocal_resolution ha] with k hk
  exact (word_equal_resolution ν Δ B z D hk.symm l k (reciprocalIndex (a k)) (x k)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
