module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Gain

/-! The gain is uniform over all tensor families in one conformal
magnetic cluster. Its exponent may depend on the limiting law. No full
scaling limit or recovery of the nonmagnetic sectors is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial.Mirror (Internal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    let G := magneticExtension (normalizedKernel Q)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Family (Space G Δ)),
      (∀ i j, v i j = v j i) → (∑ i, v i i) = 0 →
      (∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
        Insertion.Radial.spatial G Δ B (v i j) = rotate B v i j) →
      (∀ i j, Internal (v i j)) → ∀ {r t : ℝ} (ha : Stress.Insertion.Radial.Regular r),
      UnitRadius t → ∀ j : Fin 3,
      ‖∑ i, raised G Δ ha.radius i (flow G Δ t (v i j))‖ ≤
        t ^ (3+δ) * ∑ i, ‖raised G Δ ha.radius i‖ * (2 * ‖v i j‖) := by
  intro G
  obtain ⟨_,hh⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨ht,hf,_⟩ := Thermal.Dose.Sphere.Scale.critical hν hS hp hh hs hc
  obtain ⟨q,hq,hg⟩ := gain hν
  have hg' : Mirror.Gain (spin G) Δ q := (hg hS hp hQ hs).magnetic fun m l x _ =>
    congrFun (magneticExtension_spin _ m l) x
  obtain ⟨δ,hδ,_,he⟩ := Mirror.gap_above ht.conformal ht.bounded (hf 4)
  refine ⟨δ,hδ,?_⟩
  intro v hv htr hr hi r t ha hu j
  exact decay ht.conformal ht.bounded (hf 3) hg' hq hδ he v hv htr hr hi ha hu j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
