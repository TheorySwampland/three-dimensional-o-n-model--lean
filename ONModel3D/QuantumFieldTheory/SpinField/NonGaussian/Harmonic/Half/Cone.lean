module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PacketCone

/-! The two oblique half planes force the coordinate cone for the spectral law of every finite combination of mixed point words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open NonzeroQFT Set
open Critical.Rotation (Plane EnergyPoint Cross rightPlane coordinate_single spatialTrace support_cone)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse packetEnergyFourier)
variable [f.NeBot] (h : Limit.Joint ν η f v) {i : Fin 3}

abbrev polynomial (i : Fin 3) := Finsupp.linearCombination ℂ (gram h (axis i)).vector

theorem dense (i : Fin 3) : DenseRange (polynomial h i) := by
  rw [polynomial,DenseRange,← LinearMap.coe_range,Finsupp.range_linearCombination,
    (gram h (axis i)).span_vector]
  exact (gram h (axis i)).dense_domain

def expansion (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (c : Side (axis i) →₀ ℂ) (d : Point 2) :=
  ∑ a : ↥c.support × ↥c.support, star (c a.1) * c a.2 * pair ν f v a.1.val a.2.val d

theorem polynomial_coeff (c : Side (axis i) →₀ ℂ) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    coefficient h (polynomial h i c) t y =
      expansion ν f v c (t • Critical.Rotation.axis i + coordinatePacketTransverse i y) := by
  have he : polynomial h i c = ∑ p : ↥c.support, c p • (gram h (axis i)).vector p.val := by
    rw [polynomial,Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_coe_sort]
  rw [coefficient,he,map_sum,sum_inner,expansion,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,orbit,
    translate_vector,(gram h (axis i)).inner_vector,mul_assoc,← path_val i ht]
  rfl

theorem cone (c : Side (axis i) →₀ ℂ) :
    ∃ ρ : FiniteMeasure EnergyPoint, ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, coefficient h (polynomial h i c) t y =
        packetEnergyFourier ρ t y := by
  obtain ⟨ρ,hρ,he⟩ := spectrum h (polynomial h i c)
  refine ⟨ρ,support_cone hρ ?_,fun t ht y => (he t ht y).symm⟩
  intro j
  have hij := (Fin.succAbove_ne i j).symm
  have hx := eventually_all.mpr fun p : ↥c.support × ↥c.support =>
    cross h hij p.1.val p.2.val
  obtain ⟨r,hr,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and hx).exists
  refine ⟨2*r,fun s t => expansion ν f v c
    (Critical.Rotation.shift i (i.succAbove j) (2*r) s t),by positivity,?_,?_⟩
  · exact Cross.sum Finset.univ fun p => (hh p).mul (star (c p.1)*c p.2)
  intro s t hs ht
  rw [spatialTrace,he _ (by positivity),polynomial_coeff _ _ (by positivity),coordinate_single]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
