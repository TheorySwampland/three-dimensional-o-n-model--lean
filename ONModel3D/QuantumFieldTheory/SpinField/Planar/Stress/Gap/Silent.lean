module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Silent.Radial

/-! # Vanishing magnetic probes at zero shear infimum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m : ℕ}

/-- Vanishing holds for any normalization and any tensor at any center. -/
theorem Silent.single_eq_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) = 0)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2)
    {p : Point 2 × Config 2 m} (hp : Function.Injective (Fin.cons p.1 p.2)) :
    Shear.single K Δ B A l p = 0 := by
  have hd : ∀ q ∈ ({p} : Set (Point 2 × Config 2 m)), Function.Injective (Fin.cons q.1 q.2) :=
    Set.forall_mem_singleton.mpr hp
  obtain ⟨_,_,hu⟩ := Silent.single_square_le hν hS h A B l isCompact_singleton hd
  have hs := hu p (Set.mem_singleton p)
  rw [hb,mul_zero] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

/-- A zero four-point shear infimum makes both cubic components invisible
to all separated magnetic spectators, including the empty word. -/
theorem magneticProbe_vanishes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) = 0)
    (c : Part) (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective (withCenter y)) :
    target (magneticProbe K Δ (Shear.bareUnit Δ)) c l y = 0 := by
  rw [magneticProbe_target]
  exact Silent.single_eq_zero hν hS h hb _ _ _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
