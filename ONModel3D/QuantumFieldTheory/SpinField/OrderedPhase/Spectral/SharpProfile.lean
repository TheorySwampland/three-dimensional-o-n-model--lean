module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Squeeze
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Density
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellProfile

/-! The two profile comparisons use the one-norm and the maximum norm.
The constant in the lower comparison is the contribution of the two
alias frequencies on the unit window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

open Real Set

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}
  {F : FrequencyTorus → ℝ} {w : Point 2 → ℝ} {A : ℝ → ℝ}

theorem RegularInput.diagonalOrder (hρ : RegularInput G ρ) (h : RegularSpectrum ρ F) :
    DiagonalOrder F := by
  intro e
  have ht := (hρ.diagonal e).normal_shift hρ
  have hm := (diagonalFrequency_preserving e).prod (MeasurePreserving.id phaseHaar)
  have hd := h.diagonal_density e hρ.absolutelyContinuous
  filter_upwards [hm.quasiMeasurePreserving.tendsto_ae.eventually ht,
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hd,
    (diagonalSlide_preserving e).quasiMeasurePreserving.tendsto_ae.eventually hd]
    with z hz h1 h2 hlt
  unfold liftedSum
  rw [h1,h2,diagonalFrequency_slide]
  change angleNorm (diagonalFrequency e z.1).2 <
    angleNorm (diagonalFrequency e (diagonalSlide e z)).2 at hlt
  rw [diagonalFrequency_slide] at hlt
  exact mul_le_mul_of_nonneg_left (hz hlt) (by norm_num)

def oneNorm (p : Point 2) : ℝ := ∑ i, ‖p i‖

theorem norm_le_oneNorm (p : Point 2) : ‖p‖ ≤ oneNorm p := by
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ oneNorm p from Finset.sum_nonneg
    fun _ _ => norm_nonneg _)).mpr fun i => ?_
  exact Finset.single_le_sum (f := fun j => ‖p j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem oneNorm_smul {t : ℝ} (ht : 0 ≤ t) (p : Point 2) : oneNorm (t • p) = t * oneNorm p := by
  simp only [oneNorm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht, Finset.mul_sum]

theorem continuous_oneNorm : Continuous oneNorm :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm

structure SharpProfile (w : Point 2 → ℝ) (A : ℝ → ℝ) : Prop where
  axial : AxialProfile w A
  supported : ∀ p ∉ frequencyCell, w p = 0
  lower : ∀ᵐ p ∂(volume : Measure (Point 2)), oneNorm p ≤ 1 →
    A (oneNorm p) - 2 * A 1 ≤ w p

theorem DiagonalOrder.sharpProfile (ho : DiagonalOrder F) (h : RegularSpectrum ρ F) :
    SharpProfile (cellDensity ρ) (fun t => ((2*π)^3)⁻¹ * axisSup F t) := by
  refine ⟨(ho.profile h).axialProfile h, cellDensity_support ρ, ?_⟩
  filter_upwards [h.cell_ae] with p hp ht
  have hcell : p ∈ frequencyCell := by
    intro i _
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm p i).trans ((norm_le_oneNorm p).trans (ht.trans (by linarith [two_le_pi])))
  obtain ⟨hoff, he⟩ := hp hcell
  have heq : totalAngle (toFrequency p) = oneNorm p :=
    Finset.sum_congr rfl fun i _ => angleNorm_toFrequency hcell i
  rw [he, ← heq, mul_left_comm (2:ℝ), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (ho.lower h hoff (heq.le.trans ht)) (by positivity)

theorem RegularInput.exists_sharpProfile (hρ : RegularInput G ρ) :
    ∃ A, SharpProfile (cellDensity ρ) A := by
  obtain ⟨F,hF⟩ := hρ.regularSpectrum
  exact ⟨_,(hρ.diagonalOrder hF).sharpProfile hF⟩

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
