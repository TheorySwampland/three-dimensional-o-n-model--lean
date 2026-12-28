module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Truncate

/-!
# Screening between the inner and outer pinning surfaces

The one-box recovery test gives a preliminary magnetic fit to the
current. Projection to a fixed low-energy band, followed by an actual
lattice realization of its coefficients, makes the choice uniform
over all fixed wall ratios. The positive-field argument uses this
choice to place the longitudinal field in the middle annulus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

open Displacement.Report (SingleBox)

theorem matching_of_clipped (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hc : Screen.Flow.Clipped ν) : Matching ν := by
  have hm := Mode.matching hν hS h ht (prepare hν hc hs)
  obtain ⟨B,hB,hJ,_⟩ := hc
  exact hm.matching_of_prediction hν ht ⟨B,hB,hJ⟩

theorem pressure_of_clipped (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hc : Screen.Flow.Clipped ν) : Pressure.Small ν :=
  (matching_of_clipped hν hS h ht hs hc).pressure hν ht

theorem pressure_of_both (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hb : Screen.Flow.Both ν) : Pressure.Small ν :=
  pressure_of_clipped hν hS h ht hs (hb.truncate hν ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
