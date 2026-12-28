module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Leg

/-! # Single-site magnetic pinch and its low-energy compression -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Grid.Law} {t : Fin 3} {C : ℝ}

theorem rows {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {F : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K Δ) :
    ∃ C : ℝ, 0 < C ∧ Rows ν C :=
  (drops hν hS h).rows hν

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {V : ι → H} {T : H →L[ℂ] H} {M : Fin 2 → H →L[ℂ] H}

theorem Rows.magnetic (h : Rows ν C) (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hd : Dense (Submodule.span ℂ (Set.range V) : Set H))
    (hT : IsSelfAdjoint T) (hM : ∀ i, IsSelfAdjoint (M i))
    (hr : ∀ i, Realizes ν t V (fun s => T^s * M i * T^s)) :
    Magnetic ν (Real.sqrt (2*C)) (fun s => T^s) M := by
  have hs (i : Fin 2) (s : ℕ) : IsSelfAdjoint (T^s * M i * T^s) := by
    have he : star (T^s) = T^s := hT.pow s
    have hm : star (M i) = M i := hM i
    rw [IsSelfAdjoint, star_mul, star_mul, he, hm, mul_assoc]
  exact fun i => (hr i).norm_le hν hd (hs i) hC h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
