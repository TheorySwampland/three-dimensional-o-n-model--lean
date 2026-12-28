module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Regular

/-!
# Regularity of the mixed one-stress kernel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem active_regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G) (B : ℝ) :
    Visitor.Regular (Visitor.mixed G c Δ B) where
  linear l _ _ hi := active_linear hν hS h ht hn hd hG B l hi
  analytic l _ hA _ _ hi := active_analytic hν hS h ht hn hd hG hA B l hi
  zero l x y := active_zero G c Δ B l x y
  trace l x y _ := active_trace G c Δ B l x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
