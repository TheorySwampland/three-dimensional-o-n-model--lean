module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Delay

/-! Removing a common delay gives a single positive spectral measure for all depths of either harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

structure Law (G : Point 2 → ℝ) (σ : Measure EnergyPoint) : Prop where
  cone : ∀ᵐ q ∂σ, q ∈ coordinateSpectralCone
  finite : ∀ t : ℝ, 0 < t → IsFiniteMeasure (damp σ t)
  represent : ∀ t : ℝ, 0 < t → ∀ y : Plane,
    (∫ q, packetEnergyFourierKernel t y q ∂σ) = (G (place t y) : ℂ)

theorem energy {σ : Measure EnergyPoint} (hc : ∀ᵐ q ∂σ, q ∈ coordinateSpectralCone) :
    ∀ᵐ q ∂σ, 0 ≤ q.1 := by
  filter_upwards [hc] with q hq
  exact (abs_nonneg _).trans (hq 0)

theorem undelay {G : Point 2 → ℝ}
    (h : ∀ d : ℝ, 0 < d → ∃ ρ : FiniteMeasure EnergyPoint,
      (∀ᵐ q ∂ρ.toMeasure, q ∈ coordinateSpectralCone) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = (G (place (d+t) y) : ℂ)) :
    ∃ σ, Law G σ := by
  choose μ hc he using h
  have hh (d : ℝ) (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hl : d ≤ s) :
      damp (μ d hd).toMeasure (s-d) = (μ s hs).toMeasure := by
    apply unique _ _ (sub_nonneg.mpr hl) (energy (hc d hd)) (energy (hc s hs))
    intro t ht y
    rw [he d hd _ (add_nonneg ht (sub_nonneg.mpr hl)),he s hs _ ht,
      show d+(t+(s-d)) = s+t by ring]
  let σ := damp (μ 1 one_pos).toMeasure (-1)
  have hm (t : ℝ) (ht : 0 < t) : damp σ t = (μ t ht).toMeasure := by
    unfold σ
    rcases le_total 1 t with h₁|h₁
    · rw [damp_add,add_comm,← sub_eq_add_neg,hh _ _ _ ht h₁]
    rw [← hh t ht _ one_pos h₁,damp_add,damp_add,show 1-t+(-1+t) = 0 by ring,damp_zero]
  refine ⟨σ, (damp_ac _ _).ae_le (hc 1 one_pos),fun t ht => ?_,fun t ht y => ?_⟩
  · rw [hm t ht]
    infer_instance
  have h0 := transform_damp σ t 0 y
  rw [hm t ht,zero_add] at h0
  rw [← h0]
  simpa only [add_zero,packetEnergyFourier] using! he t ht 0 le_rfl y

theorem exists_law [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (b : Mode) : ∃ σ, Law (profile ν f v b) σ := by
  apply undelay
  intro d hd
  obtain ⟨ρ,hρ,he⟩ := Half.cone h (state b hd)
  refine ⟨ρ,mem_of_superset ρ.toMeasure.support_mem_ae hρ,fun t ht y => ?_⟩
  rw [← he t ht,coefficient_eq h b hd ht]
  have hs := Cluster.invariant h hη hη' b (Q := -1) (by simp) (place (d+t) y)
  rw [Matrix.neg_mulVec,Matrix.one_mulVec] at hs
  exact congrArg Complex.ofReal hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
