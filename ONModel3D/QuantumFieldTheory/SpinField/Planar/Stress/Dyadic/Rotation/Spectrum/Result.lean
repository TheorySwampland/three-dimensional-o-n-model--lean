module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Pinch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Word

/-! # Low-energy realization of the thermal and complex-angle lattice operators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Joint

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}

variable (J : Joint L K)

theorem cut (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (hR : 1 ≤ R) (hj : J.Axial j) (hk : J.Axial k) :
    Cut L j k (J.modes hR hj hk) (J.repLow R) := by
  have hv := J.projection_vac hR
  refine ⟨by rw [J.rep_one, hv], ?_, ?_, ?_, ?_⟩
  · intro n
    rw [J.heat, mul_apply_eq_comp, hv]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, L.T_vac]
  · intro n
    rw [J.rep_one, J.heat, J.P_heat]
  · intro n
    rw [J.rep_one, J.heat]
  · intro v hv
    have he : (J.modes hR hj hk).transfer (J.repLow R) 0 ((v t : ℂ) / R)
        ((v j : ℂ) / R) ((v k : ℂ) / R) = L.step v * J.P R := by
      rw [Layer.step, ← J.base_rep, ← J.shift, ← map_pow, ← map_mul]
      apply Region.restrict_eq
      intro z
      rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        J.physical_symbol htj htk hjk hR hj hk v hv z]
      rfl
    rw [he, Layer.step]
    have hb := J.high R (v t).toNat v
    rwa [show ((v t).toNat : ℝ) = (v t : ℝ) by exact_mod_cast Int.toNat_of_nonneg hv] at hb

end Joint

/-- It suffices to prove the scalar spectral inequality in one
transverse direction at a time, on the actual lattice layer. -/
theorem hasCut_of_axial {ν : Grid.Law} {R : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hR : 1 ≤ R)
    (h : ∀ t j : Fin 3, t ≠ j →
      ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
        [MeasurableSpace K] [BorelSpace K] (J : Joint (Lattice.layer hν t) K), J.Axial j) :
    HasCut ν R := by
  intro t j k htj htk hjk
  let L := Lattice.layer hν t
  obtain ⟨K, _, _, _, _, _, ⟨J⟩⟩ := L.exists_joint
  have hj := h t j htj J
  have hk := h t k htk J
  exact ⟨Lattice.Space hν t, inferInstance, inferInstance, inferInstance,
    J.band R, inferInstance, inferInstance, L, J.modes hR hj hk, J.repLow R,
    J.cut htj htk hjk hR hj hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
