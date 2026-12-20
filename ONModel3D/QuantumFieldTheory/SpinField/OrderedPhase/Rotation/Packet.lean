module

public import NonzeroQFT.SpectralPacketBernstein
public import NonzeroQFT.SpectralPacketUncompact
import NonzeroQFT.SpectralPacketFourierLaplace
import NonzeroQFT.SpectralPacketJoint

/-! The transverse positions serve as labels in the scalar Hankel
representation. A singleton packet then assembles the resulting time
laws into a common positive energy and momentum spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (SpaceTimeHankelPositive HasSpatialPacketPositivity HasSpatialPacketEnergies
    exists_spectralPacket_fourier_laplace packetMatrixQuadratic
    exists_packetPowerFourier_of_spatialPacket packetPowerFourier packetEnergyMeasure
    ae_nonneg_packetEnergyMeasure packetEnergyFourier packetEnergyFourier_packetEnergyMeasure)
open scoped ComplexOrder

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {K : ℝ → P → ℂ}

/-- Only the restriction to nonnegative times enters the joint spectrum. -/
theorem exists_joint_spectrum_on (hp : SpaceTimeHankelPositive K)
    (hc : ContinuousOn (Function.uncurry K) {p | 0 ≤ p.1})
    (hb : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ y, ‖K t y‖ ≤ B) :
    ∃ ρ : FiniteMeasure (ℝ × P), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = K t y := by
  let F (t : ℝ) := K (max t 0)
  have hF : Continuous (Function.uncurry F) :=
    hc.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      (fun p => le_max_right p.1 (0 : ℝ))
  obtain ⟨B,hB⟩ := hb
  have hbound (t : ℝ) (y : P) : ‖F t y‖ ≤ B := hB _ (le_max_right _ _) y
  have hgram (ι : Type) [Fintype ι] (c : ι → ℂ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
      (y : ι → P) :
      0 ≤ ∑ i, ∑ j, star (c i) * c j * F (s i + s j) (y j - y i) := by
    have he (i j) : max (s i + s j) 0 = s i + s j := max_eq_left (add_nonneg (hs i) (hs j))
    simpa only [F,he,zero_add,neg_sub_neg] using hp ι s hs (fun i => -y i) c 0 le_rfl
  let L (t : ℝ) (y : P) (_ _ : Unit) := F t y
  have hpos : HasSpatialPacketPositivity L := by
    intro ι _ c s hs y _
    have h := Complex.nonneg_iff.mp (hgram ι c s hs y)
    exact ⟨h.2.symm,h.1⟩
  have hE : HasSpatialPacketEnergies L := by
    intro ι _ c y _
    exact exists_spectralPacket_fourier_laplace (H := fun t u v => F t (v-u)) hgram
      (fun u v => (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
      ⟨B,fun t _ u v => hbound t (v-u)⟩ c y
  have he (t : ℝ) (y : P) : packetMatrixQuadratic L (fun _ => 1) t y = F t y := by
    simp [packetMatrixQuadratic,L]
  obtain ⟨σ,hσ⟩ := exists_packetPowerFourier_of_spatialPacket hpos hE (fun _ => 1)
    (by simp only [he]; exact hF)
    ⟨B,fun t y => by rw [he]; exact hbound t y⟩
  have hs (t : ℝ) (ht : 0 ≤ t) (y : P) : packetPowerFourier σ t y = F t y :=
    (hσ t ht y).trans (he t y)
  have h₀ : ContinuousWithinAt (fun t => packetPowerFourier σ t 0) (Set.Ici 0) 0 :=
    (hF.comp (continuous_id.prodMk continuous_const)).continuousWithinAt.congr_of_mem
      (fun t ht => hs t ht 0) le_rfl
  refine ⟨packetEnergyMeasure σ,ae_nonneg_packetEnergyMeasure σ,fun t ht y => ?_⟩
  rw [packetEnergyFourier_packetEnergyMeasure σ h₀,hs t ht]
  simp only [F,max_eq_left ht]

theorem exists_joint_spectrum (hp : SpaceTimeHankelPositive K)
    (hc : Continuous (Function.uncurry K))
    (hb : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ y, ‖K t y‖ ≤ B) :
    ∃ ρ : FiniteMeasure (ℝ × P), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = K t y :=
  exists_joint_spectrum_on hp hc.continuousOn hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
