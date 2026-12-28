module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Leg

/-!
# Rotation around the standard stress

Keep the splitting distance positive during the magnetic Ward
calculation. The resulting zero limit passes to the stress through
a common diagonal of the mirror tests and the quadrature.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Shell.Visitor

variable {Y : PointSource n} {B : ℝ}

structure Sweep (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) {n : ℕ → ℕ} (Y : PointSource n) where
  contour : Contour n
  test : Tensor
  unit : UnitTest test
  stress : PointSource n
  cubic : stress.Degree 3
  agrees : Compatible (mesh ∘ n) (Near ν Δ B z test stress)
  rigid : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ P : Split ν z Δ Y, Tendsto
    (fun j => contour.integral ν Y j
      (physical Δ B z (mesh (n j)) (width t (mesh (n j))) test)) atTop (𝓝 P.value)
  value : ℝ
  limit : Tendsto (fun j => contour.integral ν Y j (stress.X j)) atTop (𝓝 value)

theorem Sweep.zero (F : Sweep ν z Δ B Y) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hY : Y.Degree 3)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a) :
    F.value = 0 := by
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, Tendsto
      (fun j => F.contour.integral ν Y j
        (physical Δ B z (mesh (n j)) (width t (mesh (n j))) F.test)) atTop (𝓝 0) := by
    filter_upwards [F.rigid] with t h'
    obtain ⟨P, hp⟩ := h'
    rwa [P.zero hν hS h ht hn hY hv h4 ha] at hp
  obtain ⟨V, hu, hz⟩ := exists_substitute hν hS h ht hn F.cubic F.unit F.agrees
    (F.contour.integral ν Y) hf
  exact tendsto_nhds_unique F.limit (F.contour.transfer hν ht hn hu hY hz)

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
