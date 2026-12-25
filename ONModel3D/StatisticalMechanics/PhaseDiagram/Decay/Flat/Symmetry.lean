module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Even
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition

/-! The pairings of a critical spin limit in an arbitrary direction, and their
invariance under proper rotations of space, xy/endpoint.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationRealTestCLM rotationRealTestCLM_apply)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw N} {S : MomentFamily N}

/-- Internal rotations reduce every pairing to one component. -/
theorem pair_direction (hs : IsSpinSymmetric ν)
    (hl : HasFieldLimit atTop (fun j => ν.map (latticeField z (a j))) μ)
    (i : Fin N) (b : SpinSpace N) (u v : RealTest) :
    (∫ ω, ω (OrderedPhase.directionTest b u) * ω (OrderedPhase.directionTest b v) ∂μ.toMeasure) =
      ‖b‖ ^ 2 * ∫ ω, ω (componentTest i u) * ω (componentTest i v) ∂μ.toMeasure := by
  rcases eq_or_ne b 0 with rfl | hb
  · have hz (w : RealTest) : OrderedPhase.directionTest (0 : SpinSpace N) w = 0 := by
      apply SchwartzMap.ext
      intro x
      rw [OrderedPhase.directionTest_apply, smul_zero]
      rfl
    simp only [hz, map_zero, mul_zero, integral_zero, norm_zero]
    ring
  have hn := norm_ne_zero_iff.mpr hb
  have he : ‖(‖b‖⁻¹ • b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h := NonGaussian.Ratio.limit_mixedMoment_eq_component (F := latticeField z) hs
    (Eventually.of_forall fun _ => rfl) hl i he
    (f := ![‖b‖ • u, ‖b‖ • v]) (g := ![OrderedPhase.directionTest b u, OrderedPhase.directionTest b v]) (by
      intro j x
      fin_cases j
      · change u x • b = (‖b‖ * u x) • (‖b‖⁻¹ • b)
        rw [smul_smul, mul_comm ‖b‖, mul_assoc, mul_inv_cancel₀ hn, mul_one]
      · change v x • b = (‖b‖ * v x) • (‖b‖⁻¹ • b)
        rw [smul_smul, mul_comm ‖b‖, mul_assoc, mul_inv_cancel₀ hn, mul_one])
  have hc (w : RealTest) : componentTest i (‖b‖ • w) = ‖b‖ • componentTest i w :=
    map_smul (OrderedPhase.directionTest (EuclideanSpace.single i (1 : ℝ))) ‖b‖ w
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc,
    map_smul, smul_eq_mul] at h
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  ring

/-- Rotation invariance of the variance of one component. -/
theorem variance_rotation (hm : RepresentsMoments μ S) (ho : IsOSMultiplet S) (i : Fin N)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (f : RealTest) :
    (∫ ω, ω (componentTest i (rotationRealTestCLM Q hQ f)) *
        ω (componentTest i (rotationRealTestCLM Q hQ f)) ∂μ.toMeasure) =
      ∫ ω, ω (componentTest i f) * ω (componentTest i f) ∂μ.toMeasure := by
  obtain ⟨_, t, ht, hv⟩ := hm 2 (fun _ => i) (fun _ => f)
  obtain ⟨_, r, hr, hw⟩ := hm 2 (fun _ => i) (fun _ => rotationRealTestCLM Q hQ f)
  have h := ho.euclidean 2 (fun _ => i) Q 0 hQ t r fun x => by
    rw [ht, hr]
    simp only [rotationRealTestCLM_apply, add_zero]
  rw [hv, hw] at h
  simpa only [mixedMoment, Fin.prod_univ_two] using Complex.ofReal_injective h

theorem rotational_variance (hs : IsSpinSymmetric ν)
    (hl : HasFieldLimit atTop (fun j => ν.map (latticeField z (a j))) μ)
    (hm : RepresentsMoments μ S) (ho : IsOSMultiplet S) (i : Fin N) (b : SpinSpace N) :
    OrderedPhase.Spectral.RotationalVariance μ b := by
  intro Q hQ _ f _
  simp only [sq]
  rw [pair_direction hs hl i, pair_direction hs hl i, variance_rotation hm ho i Q hQ f]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
