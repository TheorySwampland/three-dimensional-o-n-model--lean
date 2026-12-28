module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-!
# Reading the same magnetic field in the lattice construction

The values of the magnetic kernels at collisions are unrestricted.
A test supported away from coincidences makes the two densities equal
everywhere, including configurations at which the two kernels may differ.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

/-- The scalar part of the mixed kernel recovers the original distributions. -/
theorem representsSeparated_spinSector (h : RepresentsSeparated M K)
    (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x) :
    RepresentsSeparated M (spinSector (correlations G)) := by
  intro n l
  refine ⟨hs n (.inl ∘ l), ?_⟩
  intro f hf hd
  have he : (fun x => (spinSector (correlations G) n l x : ℂ) * f x) =
      fun x => (K n l x : ℂ) * f x := by
    funext x
    by_cases hx : x ∈ tsupport ⇑f
    · have hi : Function.Injective x := by
        intro i j hij
        by_contra hne
        exact Set.disjoint_left.mp hd hx ⟨i, j, hne, hij⟩
      change (G n (.inl ∘ l) x : ℂ) * f x = _
      rw [hm n l x hi]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  dsimp only
  rw [he]
  exact (h n l).2 f hf hd

/-- No second choice of magnetization moments is needed in the fixed realization. -/
theorem reads_of_continuum (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : IsConformalStressTensor μ K Δ B G T) :
    Reads μ Δ B (K 4) (correlations G) := by
  refine ⟨fun n l => ht.conformal.smooth n (continuumLabel ∘ l),
    ⟨M, h.reconstruction.1,
      representsSeparated_spinSector h.separated ht.conformal.smooth ht.magnetization⟩,
    ht.magnetization 4, ?_⟩
  intro y hy A D hA ha hD hd
  have he : continuumLabel ∘ ![Label.tensor A, Label.tensor D] =
      ![.inr A, .inr D] := by
    funext i
    fin_cases i <;> rfl
  rw [correlations, he]
  exact ht.twoPoint y hy A D hA ha hD hd

/-- The continuum and lattice data have the same fourth moment, mixed
kernel and contact functional. -/
theorem lattice_of_limits (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : IsConformalStressTensor μ K Δ B G T) (hd : Calibrated ν Δ B z D)
    (hl : HasLatticeLimits ν S z Δ B G T D) : IsLatticeStressTensor ν S z μ K Δ B G T D :=
  ⟨ht, hd, reads_of_continuum h ht, hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
