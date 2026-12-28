module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Multiplet

/-!
# Detecting the full local Ward law with two magnetic points

The dilation field vanishes at the first magnetic point. Its charge
on a small fixed sphere therefore reads just the scaling dimension
in the Ward unit. This test uses the one-stress magnetic kernel alone.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation Filter MeasureTheory QFTInfra.CFT
open Critical.Interaction hiding radius
open Shear.Single (ordered)
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B D : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

def pairDilation (G : ScalarStressKernel 2 (Fin 2)) : ℝ :=
  localCharge G (Pole.colors 0 0) Pole.centers id (bell 4 0)

theorem pair_captures : Captures (bell 4 0) Pole.centers 0 := by
  refine captures_bell (y := Pole.centers) (i := 0) (k := 4) ?_
  intro b hb
  have he : b = 1 := by omega
  rw [he]
  change 2 * width 4 < radius (StressTensor.Charge.e - 0)
  rw [sub_zero, Pole.unit_radius]
  norm_num [width]

theorem pair_action (hK : UnitTwoPoint K Δ) :
    localAction Δ (K 2 (Pole.colors 0 0)) Pole.centers id 0 = Δ := by
  have h₀ : Pole.centers 0 = 0 := rfl
  simp [localAction, h₀, jac_id, Pole.magnetic hK]

theorem LocalLaw.pair (hl : LocalLaw G K Δ) (hK : UnitTwoPoint K Δ) :
    pairDilation G = Δ :=
  (hl.isolated (Pole.colors 0 0) Pole.injective contDiff_id Killing.dilation
    pair_captures).trans (pair_action hK)

theorem pairDilation_of_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 D)) (B : ℝ) :
    pairDilation (ordered K Δ B) = D / B * Δ := by
  rw [pairDilation, localCharge_of_shear hν hS h hl B _ Pole.injective contDiff_id
    Killing.dilation pair_captures.smooth pair_captures.compact pair_captures.local_eq]
  simp [ite_mul, pair_action h.normalization]

/-- The bare flux reads the signed multiple of the shear square,
including the case of a zero shear. -/
theorem pairDilation_bare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 D)) :
    pairDilation (ordered K Δ (Shear.bareUnit Δ)) = -(8*Real.pi/3) * D := by
  have hd : 0 < Δ := one_half_pos.trans h.lower
  rw [pairDilation_of_shear hν hS h hl, Shear.bareUnit]
  field_simp

theorem shear_of_pairDilation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (he : pairDilation (ordered K Δ B) = Δ) :
    B ≠ 0 ∧ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) := by
  have hd := (one_half_pos.trans h.lower).ne'
  have ht := Shear.square_tendsto hν hS h
  rw [pairDilation_of_shear hν hS h ht] at he
  have hb : B ≠ 0 := by
    intro hz
    rw [hz, div_zero, zero_mul] at he
    exact hd he.symm
  have hi := mul_right_cancel₀ hd (he.trans (one_mul Δ).symm)
  rw [div_eq_one_iff_eq hb] at hi
  exact ⟨hb, hi ▸ ht⟩

theorem localLaw_iff_pairDilation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    LocalLaw (ordered K Δ B) K Δ ↔ pairDilation (ordered K Δ B) = Δ := by
  refine ⟨fun hl => hl.pair h.normalization, fun he => ?_⟩
  obtain ⟨hb,ht⟩ := shear_of_pairDilation hν hS h he
  exact localLaw hν hS h hb ht

theorem localLaw_iff_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    LocalLaw (ordered K Δ B) K Δ ↔
      B ≠ 0 ∧ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) :=
  ⟨fun hl => shear_of_pairDilation hν hS h (hl.pair h.normalization),
    fun hb => localLaw hν hS h hb.1 hb.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
