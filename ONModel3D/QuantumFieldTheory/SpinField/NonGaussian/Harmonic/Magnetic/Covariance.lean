module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Average

/-! The magnetic profile gives the whole covariance of each component. The factor two comes from the spin dimension and the reference mass is shared by every test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

theorem discrete_sum (hν : IsFreeBoundaryState betaChi ν) (i : ℕ)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    discrete ν i f g = sum ν i f g / (((2:ℝ)^i)^6 * Threshold.axial ν (2^i)) := by
  have ha := Threshold.axial_pos hν (2^i)
  have he (Z : Point 2) :
      density ν i Z * gridAverage (Volume.scale i) f g Z =
        ((2:ℝ)^i * Threshold.axial ν (2^i))⁻¹ *
        (OrderedPhase.Rotation.gridKernel (twoPoint ν) (Volume.scale i) Z *
           gridAverage (Volume.scale i) f g Z) := by
    change twoPoint ν (index i Z) / Threshold.axial ν (2^i) * _ =
      _ * (((2:ℝ)^i * twoPoint ν (index i Z)) * _)
    field_simp
  simp only [discrete,he,integral_const_mul,
    OrderedPhase.Rotation.integral_grid_pair _ _ _ _ hf hg,sum,sample]
  simp only [Volume.scale]
  field_simp

theorem discrete_pair (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (i : ℕ) (l : Fin 2) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    discrete ν i f g = (2 * (boxSum ν (2^i) /
      (((2:ℝ)^i)^3 * Threshold.axial ν (2^i)))) * windowPair (ν.map (F (mesh i))) l f g := by
  rw [discrete_sum hν i hf hg,pair hν hF i l]
  have hh := Critical.amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg
    (n := 2^i) (by positivity)
  rw [← Threshold.boxSum_eq] at hh
  push_cast at hh
  have he := Threshold.axial_pos hν (2^i)
  have hX := Threshold.boxSum_pos hν (2^i)
  have ha := (eq_div_iff (show ((2:ℝ)^i)^3 * boxSum ν (2^i) ≠ 0 by positivity)).mpr hh
  rw [ha]
  field_simp

theorem pairing (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hF : IsNormalized ν F)
    (hl : HasFieldLimit atTop (fun n => ν.map (F (mesh (v n)))) μ)
    (l : Fin 2) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    form (Pair.profile ν atTop v .magnetic) f g =
      (2 * mass ν atTop v 1) * windowPair μ l f g := by
  have hw := Ratio.tendsto_pair hl (componentTest l f) (componentTest l g)
  have hh := ((Volume.unit_mass h hη).const_mul 2).mul hw
  exact tendsto_nhds_unique (discrete_limit h hη hf hg)
    (hh.congr' (.of_forall fun n => (discrete_pair h.free hF (v n) l hf hg).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
