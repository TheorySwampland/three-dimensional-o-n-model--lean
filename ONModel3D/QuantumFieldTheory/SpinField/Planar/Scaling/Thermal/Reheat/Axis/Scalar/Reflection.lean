module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial

/-! All finite magnetic point words, in one and the same reflected
Hilbert space, with the magnetic field unit restored before taking
linear combinations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Rotation QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped InnerProductSpace

structure Probe where
  n : ℕ
  label : Fin n → Fin 2
  position : Config 2 n
  positive : Rotation.Positive 0 position

theorem Probe.separated (p : Probe) {t : ℝ} (ht : 0 < t) :
    Function.Injective (Fin.cons (axisPoint (-t)) p.position) := by
  apply Fin.cons_injective_iff.mpr
  refine ⟨?_,fun _ _ he => p.positive.2 (congrFun he 0)⟩
  rintro ⟨j,hj⟩
  have he := congrFun hj 0
  have := p.positive.1 j
  simp [axisPoint] at he
  linarith

structure Reflection (Q : FieldLaw 2) where
  moments : MomentFamily 2
  density : Rotation.Kernel 2
  c : ℝ
  pos : 0 < c
  mirrors : JointMirrors moments
  charted : ChartDensity moments density
  measured : ∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ Rotation.chart n →
    Equator.Magnetic.kernel Q n l X = c ^ n * density n l X

variable {S : LatticeFamily} {Q : FieldLaw 2}

namespace Reflection

theorem of_family (hS : IsRawField S) (hQ : Q ∈ family S) : Nonempty (Reflection Q) := by
  obtain ⟨M,K,c,hc,hr,hd,hK⟩ := Axis.chart hS hQ
  exact ⟨⟨M,K,c,hc,hr,hd,hK⟩⟩

variable (B : Reflection Q)

abbrev Space := (B.mirrors.axis 0).gram.Space

def vector (p : Probe) : B.Space :=
  (B.c:ℂ)^p.n • point (B.mirrors.axis 0) p.label p.position

theorem gram (p q : Probe) : ⟪B.vector p,B.vector q⟫_ℂ =
    (Equator.Magnetic.kernel Q (p.n+q.n) (Fin.append p.label q.label)
      (mirrorPair 0 p.position q.position) : ℂ) := by
  rw [vector,vector,inner_smul_left,inner_smul_right,map_pow,Complex.conj_ofReal]
  erw [B.charted.point_gram _ p.label q.label p.positive q.positive,
    B.measured _ _ _ (p.positive.pair q.positive)]
  rw [Complex.ofReal_mul,Complex.ofReal_pow,pow_add,mul_assoc]

end Reflection

/-- The traceless part, with the differentiated point last. -/
abbrev Entries := (n : ℕ) → (Fin n → Fin 2) → Config 2 n → Fin 3 → Fin 3 → Point 2 → ℝ

/-- Reflection of the time index contributes a minus sign. -/
def divergence (F : Entries) (t : ℝ) (p : Probe) : ℂ :=
  (-(∑ i : Fin 3, fderiv ℝ (F p.n p.label p.position i 0)
    (axisPoint (-t)) (Rotation.axis i)) : ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
