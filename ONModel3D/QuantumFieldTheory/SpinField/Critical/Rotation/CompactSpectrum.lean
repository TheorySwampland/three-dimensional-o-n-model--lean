module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CompactWord
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PacketCone

/-! The coefficient law of every compactly supported polynomial lies
in the coordinate cone. The two indices of the finite sum vary independently
in size, test function and component labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor coordinateFieldMirror coordinatePacketTransverse packetEnergyFourier)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}

abbrev AxisWord (N : ℕ+) (i : Fin 3) := CompactWord N (half (coordinateFieldMirror i))

variable (h : Reflected M (coordinateFieldMirror i))

abbrev polynomial := Finsupp.linearCombination ℂ (compactVector h)

theorem polynomial_coeff (c : AxisWord N i →₀ ℂ) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    coefficient h (polynomial h c) t y =
      ∑ p : ↥c.support × ↥c.support,
        star (c p.1) * c p.2 *
        M (p.1.val.val.order+p.2.val.val.order)
          (Fin.append p.1.val.val.labels p.2.val.val.labels)
          (clusterTensor (Reconstruction.reflect (coordinateFieldMirror i).reflect p.1.val.val.test)
            p.2.val.val.test (t • axis i + coordinatePacketTransverse i y)) := by
  have he : polynomial h c = ∑ p : ↥c.support, c p • h.gram.vector p.val.val := by
    rw [polynomial,Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_coe_sort]
    rfl
  rw [coefficient,he,map_sum,sum_inner,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,orbit,h.translate_matrix,
    orbitOffset_val i ht,mul_assoc]

theorem compact_spectrum (hr : JointMirrors M) (c : AxisWord N i →₀ ℂ) :
    ∃ ρ : FiniteMeasure EnergyPoint, ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y : Plane,
        coefficient h (polynomial h c) t y = packetEnergyFourier ρ t y := by
  obtain ⟨ρ,hρ,he⟩ := exists_spectrum h (polynomial h c)
  refine ⟨ρ,?_,fun t ht y => (he t ht y).symm⟩
  apply hr.support i (ι := ↥c.support × ↥c.support)
    (fun p => p.1.val.val.labels) (fun p => p.2.val.val.labels)
    (fun p => Reconstruction.reflect (coordinateFieldMirror i).reflect p.1.val.val.test)
    (fun p => p.2.val.val.test) (fun p => reflect_compact _ p.1.val.property)
    (fun p => p.2.val.property) (fun p => star (c p.1) * c p.2) hρ
  exact fun t ht y => (he t ht.le y).trans (polynomial_coeff h c ht.le y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
