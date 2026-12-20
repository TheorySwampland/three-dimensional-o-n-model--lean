module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Orbit
public import NonzeroQFT.SpectralPacketJoint

/-! The old spatial Bernstein and Bochner construction takes the
coefficient of a vector in the labelled reflection space. Each finite
superposition uses its own positive normal-time law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse coordinatePacketTransverse_reflect
    coordinatePacketTransverse_at_normal packetMatrixQuadratic HasSpatialPacketPositivity
    HasSpatialPacketEnergies exists_packetPowerFourier_of_spatialPacket
    packetPowerFourier packetEnergyFourier packetEnergyMeasure ae_nonneg_packetEnergyMeasure
    packetEnergyFourier_packetEnergyMeasure)
open scoped InnerProductSpace NNReal

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}
  (h : Reflected M (coordinateFieldMirror i)) (x : h.gram.Space)

/-- A singleton packet indexes a fixed vector, which can already be a
linear combination of words with unrelated labels and orders. -/
def onePacket (t : ℝ) (y : Plane) (_ _ : Unit) : ℂ := coefficient h x t y

theorem onePacket_positive : HasSpatialPacketPositivity (onePacket h x) := by
  intro ι _ c s hs y g
  let v (r : ι) := c r • orbit h (s r) (y r) x
  have he : (∑ r, ∑ u, star (c r) * c u * onePacket h x (s r+s u) (y u-y r) (g r) (g u)) =
      ⟪∑ r, v r,∑ r, v r⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro r _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold v onePacket
    rw [inner_smul_left,inner_smul_right,orbit_gram h x (hs r) (hs u),starRingEnd_apply,
      mul_assoc]
  dsimp only
  rw [he]
  exact ⟨inner_self_im (𝕜 := ℂ) _,(inner_self_eq_norm_sq (𝕜 := ℂ) _).trans_ge (sq_nonneg _)⟩

theorem onePacket_energies : HasSpatialPacketEnergies (onePacket h x) := by
  intro ι _ c y g
  let v (r : ι) := c r • orbit h 0 (y r) x
  obtain ⟨ρ,hρ⟩ := exists_time_law h (normal (axis_forward i)) (∑ r, v r)
  refine ⟨ρ,fun t ht => ?_⟩
  rw [← hρ t ht,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro u _
  unfold v onePacket
  rw [map_smul,timeAt_orbit,inner_smul_left,inner_smul_right,
    orbit_gram h x le_rfl ht,zero_add,starRingEnd_apply,mul_assoc]

theorem onePacket_value (t : ℝ) (y : Plane) :
    packetMatrixQuadratic (onePacket h x) (fun _ => 1) t y = coefficient h x t y := by
  simp [packetMatrixQuadratic,onePacket]

/-- The same positive energy and momentum measure works at every
nonnegative time, including zero, and for all transverse translations. -/
theorem exists_spectrum :
    ∃ ρ : FiniteMeasure (ℝ × Plane), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, packetEnergyFourier ρ t y = coefficient h x t y := by
  obtain ⟨σ,hσ⟩ := exists_packetPowerFourier_of_spatialPacket
    (onePacket_positive h x) (onePacket_energies h x) (fun _ => 1)
    (by simp only [onePacket_value]; exact continuous_coefficient h x)
    ⟨‖x‖*‖x‖,fun t y => by rw [onePacket_value]; exact norm_coefficient h x t y⟩
  have he (t) (ht : 0 ≤ t) (y) : packetPowerFourier σ t y = coefficient h x t y :=
    (hσ t ht y).trans (onePacket_value h x t y)
  have hc : Continuous (fun t => coefficient h x t 0) := by
    have ht : Continuous (fun t : ℝ => (t,(0 : Plane))) :=
      continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using (continuous_coefficient h x).comp ht
  have hs : ContinuousWithinAt (fun t => packetPowerFourier σ t 0) (Set.Ici 0) 0 :=
    hc.continuousWithinAt.congr_of_mem (fun t ht => he t ht 0) le_rfl
  exact ⟨packetEnergyMeasure σ,ae_nonneg_packetEnergyMeasure σ,fun t ht y =>
    (packetEnergyFourier_packetEnergyMeasure σ hs t y).trans (he t ht y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
