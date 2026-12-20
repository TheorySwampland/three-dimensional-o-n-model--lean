/-
SPDX-License-Identifier: Apache-2.0
Adapted from TheoryLandscape/three-dimensional-ising-model-lean
556d5061f6ba8ddf87e684cc077620ae24f5ca06,
support/NonzeroQFT/TwoPointTubeAngular.lean (Yurie, 2026).
The real trace and mass bound below are hypotheses on a scalar covariance.
The holomorphic extension uses NonzeroQFT.TwoPointTubeChart directly.
-/
module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Angular
public import NonzeroQFT.TwoPointTubeGeometry
public import NonzeroQFT.SpectralPacketUncompact

/-! Angular charts from delayed Fourier–Laplace representations of
two-point functions. Each delay may have its own sequence of measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (angularVerticalStrip planeRotation coordinatePlaneRotation_mulVec_left
    coordinatePacketTransverse coordinatePacketTransverse_split packetEnergyFourier
    complexPlaneAction complexPlaneAction_ofReal differentiable_complexPlaneAction
    coordinateTubeMargin coordinateTubeMargin_twoPointAngularChart
    coordinateTubeMargin_twoPointTubeCoordinates
    twoPointTubeCoordinates differentiable_twoPointTubeCoordinates
    twoPointTubeDelay twoPointAngularStrip_of_spectral_approximations)
open scoped Topology

def HasPacketLimit (C : Point 2 → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin 3) (d : ℝ), 0 < d → d ≤ 1 →
    ∃ σ : ℕ → FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ n, (σ n).toMeasure.support ⊆ coordinateSpectralCone) ∧
      (∀ n, (σ n).toMeasure.real Set.univ ≤ B / d ^ 3) ∧
      ∀ t : ℝ, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun n => packetEnergyFourier (σ n) t y) atTop
          (𝓝 (C ((d + t) • Pi.single i 1 + coordinatePacketTransverse i y) : ℂ))

variable {C : Point 2 → ℝ}

private theorem trace_at_delay {i : Fin 3} {d : ℝ}
    {σ : ℕ → FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2))}
    (ht : ∀ t : ℝ, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n => packetEnergyFourier (σ n) t y) atTop
        (𝓝 (C ((d + t) • Pi.single i 1 + coordinatePacketTransverse i y) : ℂ)))
    (x : Point 2) (hd : d < x i) :
    Tendsto (fun n => spectralTubeTransform (σ n).toMeasure
      (twoPointTubeDelay d (twoPointTubeCoordinates i (fun k => (x k : ℂ))))) atTop (𝓝 (C x : ℂ)) := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j : Fin 2 => x (i.succAbove j))
  have he : twoPointTubeDelay d (twoPointTubeCoordinates i (fun k => (x k : ℂ))) =
      ![((x i - d : ℝ) : ℂ),((y 0 : ℝ) : ℂ),((y 1 : ℝ) : ℂ)] := by
    funext k
    fin_cases k <;> simp [twoPointTubeDelay,twoPointTubeCoordinates,y]
    rfl
  have hx : (d + (x i - d)) • Pi.single i 1 + coordinatePacketTransverse i y = x := by
    rw [add_sub_cancel]
    exact coordinatePacketTransverse_split i x
  have h := ht (x i - d) (sub_pos.mpr hd) y
  rw [hx] at h
  simp only [he,spectralTubeTransform_real]
  exact h

theorem HasPacketLimit.angularCharts (h : HasPacketLimit C) : AngularCharts C := by
  obtain ⟨B,hB,hpacket⟩ := h
  intro i j hij x t hpos
  let Y (s : ℝ) := (planeRotation i j s).mulVec x
  let γ := Y t i / 2
  have hγ : 0 < γ := half_pos hpos
  have hc : Continuous fun s => Y s i := by
    simp only [Y,planeRotation,coordinatePlaneRotation_mulVec_left hij]
    fun_prop
  obtain ⟨r,hr,hgap⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds (show γ < Y t i from half_lt_self hpos))
  let Z (z : ℂ) := twoPointTubeCoordinates i (complexPlaneAction i j z (fun k => (x k : ℂ)))
  have hZ : Differentiable ℂ Z :=
    (differentiable_twoPointTubeCoordinates i).comp (differentiable_complexPlaneAction i j _)
  have hmargin : ∀ z ∈ angularVerticalStrip t r,
      γ * Real.exp (-|z.im|) ≤ coordinateTubeMargin 0 (Z z) := by
    intro z hz
    have ht : γ < Y z.re i := hgap (by simpa [Metric.mem_ball,Real.dist_eq] using
      (show |z.re - t| < r from hz))
    have he := coordinateTubeMargin_twoPointAngularChart hij x z.re z.im (hγ.trans ht).le
    rw [Complex.re_add_im] at he
    exact (mul_le_mul_of_nonneg_right ht.le (Real.exp_nonneg _)).trans_eq he.symm
  obtain ⟨D,hD,F,hF,hreal,hbound⟩ := twoPointAngularStrip_of_spectral_approximations
    (profile := fun s => (C (Y s) : ℂ)) hγ hB hZ hmargin (by
      intro d hd hd₁
      obtain ⟨σ,hcone,hmass,ht⟩ := hpacket i d hd hd₁
      refine ⟨σ,hcone,hmass,fun s _ hds => ?_⟩
      have he : Z s = twoPointTubeCoordinates i (fun k => (Y s k : ℂ)) := by
        unfold Z Y
        rw [complexPlaneAction_ofReal hij]
      rw [he,coordinateTubeMargin_twoPointTubeCoordinates] at hds
      have htime : d < Y s i := by
        simpa [coordinateTubeMargin] using hds
      simp only [he]
      exact trace_at_delay ht (Y s) htime)
  exact ⟨r,D,F,hr,hD,hF,hreal,hbound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
