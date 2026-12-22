module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Packet

/-! The same vector supplies the normal half-line and the transverse translations. The existing packet representation gives their joint positive spectrum. -/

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

open Critical.Rotation (Plane orbitOffset continuous_orbitOffset orbitOffset_val)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse
  coordinatePacketTransverse_reflect SpaceTimeHankelPositive packetEnergyFourier)
open scoped ComplexOrder
variable {i : Fin 3} [f.NeBot] (h : Limit.Joint ν η f v)

abbrev Space (i : Fin 3) := (gram h (axis i)).Space

def path (i : Fin 3) (t : ℝ) (y : Plane) : Offset (axis i) := orbitOffset i t y

omit [f.NeBot] in
theorem path_val (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    (path i t y).val = t • Critical.Rotation.axis i + coordinatePacketTransverse i y :=
  orbitOffset_val _ ht _

def orbit (i : Fin 3) (t : ℝ) (y : Plane) : Space h i →L[ℂ] Space h i :=
  translate (P := axis i) h (path i t y)

def coefficient (x : Space h i) (t : ℝ) (y : Plane) := ⟪x,orbit h i t y x⟫_ℂ

theorem continuous_coefficient (x : Space h i) :
    Continuous (Function.uncurry (coefficient h x)) :=
  continuous_const.inner ((continuous_translate h x).comp (continuous_orbitOffset i))

theorem norm_coefficient (x : Space h i) (t : ℝ) (y : Plane) :
    ‖coefficient h x t y‖ ≤ ‖x‖ * ‖x‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (translate_contraction h _ x) (norm_nonneg _))

omit [f.NeBot] in
theorem orbit_adjoint_add (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    adj (P := axis i) (path i s y) + path i t z = path i (s+t) (z-y) := by
  apply Subtype.ext
  change -(coordinateFieldMirror i).reflect (path i s y).val +
    (path i t z).val = (path i (s+t) (z-y)).val
  rw [path_val i hs,path_val i ht,path_val i (add_nonneg hs ht),
    map_add,map_smul,(Critical.Rotation.axis_forward i).reflected,coordinatePacketTransverse_reflect,
    smul_neg,add_smul,map_sub]
  abel

theorem orbit_gram (x : Space h i) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    ⟪orbit h i s y x,orbit h i t z x⟫_ℂ = coefficient h x (s+t) (z-y) := by
  rw [orbit,orbit,translate_adjoint,← translate_add,orbit_adjoint_add i hs ht]
  rfl

theorem hankel (x : Space h i) : SpaceTimeHankelPositive (coefficient h x) := by
  intro I _ s hs y c t ht
  let r (a : I) := t/2+s a
  have hr (a : I) : 0 ≤ r a := add_nonneg (by positivity) (hs a)
  let V (a : I) := c a • orbit h i (r a) (-y a) x
  have he (a b : I) : star (c a) * c b * coefficient h x (t+s a+s b) (y a-y b) =
      ⟪V a,V b⟫_ℂ := by
    rw [show t+s a+s b = r a + r b by unfold r; ring]
    simp only [V,inner_smul_left,inner_smul_right,orbit_gram h x (hr a) (hr b),
      neg_sub_neg,starRingEnd_apply,mul_assoc]
    ring
  simp_rw [he,← inner_sum,← sum_inner]
  exact Complex.nonneg_iff.mpr ⟨(inner_self_eq_norm_sq (𝕜 := ℂ) _).trans_ge (sq_nonneg _),
    (inner_self_im (𝕜 := ℂ) _).symm⟩

theorem spectrum (x : Space h i) :
    ∃ ρ : FiniteMeasure (ℝ × Plane), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, packetEnergyFourier ρ t y = coefficient h x t y :=
  OrderedPhase.Rotation.exists_joint_spectrum_on (hankel h x)
    (continuous_coefficient h x).continuousOn ⟨_,fun t _ y => norm_coefficient h x t y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
