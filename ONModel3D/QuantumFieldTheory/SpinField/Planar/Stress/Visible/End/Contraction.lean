module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Result

/-! The radial contraction of a finite local observable is defined
even when some windows contain the center. Its pairing with each
separated exterior family is the actual ordinary magnetic moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space)
open Shear.Net.Window (contraction contraction_norm contraction_inner contraction_atom
  interior_of_valid radial_eq raw)

namespace Table

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Table ι} {B : Table κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

def contracted (A : Table ι) (ha : A.InRegion {z | radius z < 1}) :
    Space (magneticExtension K) Δ :=
  contraction hν hS h (wardMoments_of_limit h.convergence) 0 unitWidth
    (localValue (wardMoments_of_limit h.convergence) A ha)

theorem contracted_norm (hab : (A.join B).InRegion {z | radius z < 1}) :
    ‖contracted hν hS h (A.join B) hab‖ ≤ normFour μ A * normFour μ B :=
  (contraction_norm hν hS h (wardMoments_of_limit h.convergence) 0 unitWidth
    (localValue _ (A.join B) hab)).trans (ordinary_norm (wardMoments_of_limit h.convergence) A B)

theorem contracted_inner (ha : A.InRegion {z | radius z < 1}) (hb : B.valid) :
    ⟪contracted hν hS h A ha, vector (magneticExtension K) Δ B⟫_ℝ =
      ∫ φ, A.value φ * (B.invert Δ).value φ ∂μ.toMeasure := by
  have hw := wardMoments_of_limit h.convergence
  rw [← ordinary_pair hw, vector, inner_sum,
    show ordinary hw (B.invert Δ) = ∑ i, B.coeff i • raw hw ((B.term i).invert Δ) from rfl,
    inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  have he := contraction_inner hν hS h hw 0 unitWidth (localValue hw A ha) (interior_of_valid (hb i))
  rw [Block.place_id, radial_eq (magneticExtension_conformal hν hS h) (hb i)] at he
  exact congrArg (B.coeff i * ·) he.symm

theorem contracted_eq (ha : A.InRegion {z | radius z < 1}) (hb : A.valid) :
    contracted hν hS h A ha = vector (magneticExtension K) Δ A := by
  have hw := wardMoments_of_limit h.convergence
  let P : ι → Shear.Net.localSpace μ 0 1 := fun i => ⟨raw hw (A.term i), (ha i).local_mem hw⟩
  have he : localValue hw A ha = ∑ i, A.coeff i • P i := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rfl
  let L : Shear.Net.localSpace μ 0 1 →L[ℝ] Space (magneticExtension K) Δ :=
    contraction hν hS h hw 0 unitWidth
  change L (localValue hw A ha) = _
  rw [he, map_sum, vector]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have hp : (P i : Shear.Net.Space μ) = raw hw ((A.term i).place Δ unitWidth 0) := by
    rw [Block.place_id]
  have hi := contraction_atom hν hS h hw 0 unitWidth (P i) (interior_of_valid (hb i)) hp
  rw [radial_eq (magneticExtension_conformal hν hS h) (hb i)] at hi
  exact congrArg (A.coeff i • ·) hi

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
