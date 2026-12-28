module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Estimate

/-!
# The special conformal flux vanishes at infinity

Averaging over the orthogonal group acting on spins does not change
the pairing with the stress. This permits the use of the strict scalar
prediction estimate for the centered polar projection of the remaining
word. The degree of the local source only enters the cost of its initial
box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- No conformal transformation law at the distinguished source is needed.
Its prediction degree and the separated magnetic limits suffice. -/
theorem infinity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (B : ℝ) (b : Point 2) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) :
    Tendsto (fun r : ℝ => r^4 * ∫ u in unitShell,
      Compact.active G c Δ B (strain (field b) u) l (r • u) y) atTop (𝓝 0) :=
  Infinity.of_decay hν hS h ht hn hd hG b hy (Infinity.decay hν hS h ht hn hd B l hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
