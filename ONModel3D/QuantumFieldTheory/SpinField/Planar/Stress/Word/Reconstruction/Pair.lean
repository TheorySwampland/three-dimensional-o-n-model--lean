module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Row

/-! Fixed-width split rows and the limiting value at a polarized head slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
  {l : Fin n → Fin 2 ⊕ Tensor} {a : ℕ → Spacing}

variable {x : ℕ → Site} {y : ℕ → Fin n → Site} {p : Point 2} {q : Config 2 n}

/-- The single-variable continuum split function at physical coordinate
width `t`. The Euclidean half-separation on a face diagonal is `√2 t`. -/
def split (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor) (p : Point 2)
    (l : Fin n → Fin 2 ⊕ Tensor) (q : Config 2 n) (t : ℝ) : ℝ :=
  splitStress G Δ B (Real.sqrt 2 * t) A p l q

def fixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing) (A : Tensor)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : ℕ → Site) (y : ℕ → Fin n → Site) (k : ℕ) : ℝ :=
  word ν Δ B z D (a k) k (referenceSlot ∘ Fin.cons (.inr A) l) (Fin.cons (x k) (y k))

theorem fixed_symmetric (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing) (A : Tensor)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : ℕ → Site) (y : ℕ → Fin n → Site) :
    fixed ν Δ B z D a (Splitting.symmetricPart A) l x y = fixed ν Δ B z D a A l x y := by
  funext k
  simp only [fixed, Fin.comp_cons, referenceSlot,
    symmetricPart_of_symm (Splitting.symmetricPart_symm A)]

theorem rows (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (ih : ∀ i : Fin 2, Reads ν Δ B z D G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (ha : Vanishing a) (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hinj : Function.Injective (Fin.cons p q)) (A : Tensor) :
    RowLimit a (growing ν Δ B z D a A l x y) (split G Δ B A p l q) := by
  filter_upwards [grow_rows hν hS h hD ih ha hx hy hinj A] with t ht R hR hu
  exact (ht R hR hu).congr fun k => (growing_eq ν Δ B z D a A l x y R k).symm

theorem split_limit (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (hinj : Function.Injective (Fin.cons p q)) (A : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    Tendsto (split G Δ B (Splitting.symmetricPart A) p l q) (𝓝[>] 0)
      (𝓝 (G (n + 1) (Fin.cons (.inr A) l) (Fin.cons p q))) := by
  have ht : Tendsto (fun t : ℝ => Real.sqrt 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero, id_eq] using TendstoNhdsWithinIoi.const_mul
      (by positivity : 0 < Real.sqrt 2) (show Tendsto id (𝓝[>] 0) (𝓝[>] (0 : ℝ)) from tendsto_id)
  rw [← Splitting.head_symmetric_of_polarized hg hinj l A]
  exact (hs n l q p hinj _ (Splitting.symmetricPart_symm A)).comp ht

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
