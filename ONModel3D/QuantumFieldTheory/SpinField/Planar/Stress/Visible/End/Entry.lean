module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

/-! The chart reading of an exact dimension-three stress state
is the one-stress kernel. The two off-diagonal labels have the same
polarization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space magnify)
open WardFlux (entry)

variable {K : Kernel 2} {μ : FieldLaw 2} {Δ B : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} {x : Point 2} {y : Config 2 n} {q : ℝ}

theorem measure_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hq : 0 < q) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (magnify q (x,y) i)) :
    Expansion.measure (magneticExtension K) Δ l q x y
        (Shear.stressState (magneticExtension K) Δ B A) =
      Shear.single K Δ B A l (x,y) := by
  have hi : Function.Injective (Fin.cons x y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
    rintro ⟨i, rfl⟩
    have hi := hd i
    norm_num [magnify, radius] at hi
  rw [Shear.single_magnify hν hS h hq A B l (p := (x,y)) hi hd, inverse_scale hq,
    Expansion.measure, innerSL_apply_apply, real_inner_smul_left, outerState,
    real_inner_smul_left, real_inner_comm]

def stressEntry (K : Kernel 2) (Δ B : ℝ) (a b : Fin 3) :
    Space (magneticExtension K) Δ :=
  Shear.stressState (magneticExtension K) Δ B (Splitting.symmetricPart (Matrix.single a b 1))

theorem measure_stressEntry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hq : 0 < q)
    (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) (a b : Fin 3) :
    Expansion.measure (magneticExtension K) Δ l q x y (stressEntry K Δ B a b) =
      entry (Shear.Single.ordered K Δ B) l y a b x := by
  rw [stressEntry, measure_single hν hS h hq _ _ l hy hd, entry, WardFlux.Single.model_pair]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
