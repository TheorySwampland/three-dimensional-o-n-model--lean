module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.SpinNeedle

/-! A spin bond on two chords gives an easy-plane interaction, two
one-site fields and one constant. Coincident endpoints are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open Multi Multi.EasyPlane
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {V : Type}

def attenuate (c : V → Chord (Transverse i j)) (p : V → ℝ) : V → ℝ :=
  fun v => p v * (c v).radius

theorem attenuate_nonneg (c : V → Chord (Transverse i j)) {p : V → ℝ} (hp : 0 ≤ p) :
    0 ≤ attenuate c p := fun v => mul_nonneg (hp v) (c v).radius_pos.le

theorem source_alongSpin [Fintype V] (h : i ≠ j) (c : V → Chord (Transverse i j))
    (p : V → ℝ) (ω : V → Rotor) :
    source i j p (alongSpin h c ω) = planeSource (attenuate c p) ω := by
  simp only [source,alongSpin,coord_chordSpin,planeSource,attenuate,Complex.ofReal_mul,mul_assoc]

def planarCoupling (β : ℝ) (c d : Chord (Transverse i j)) : ℝ := β * c.radius * d.radius
def axialCoupling (β : ℝ) (c d : Chord (Transverse i j)) : ℝ :=
  planarCoupling β c d * ⟪c.axis,d.axis⟫_ℝ
def endpointField (β : ℝ) (c d : Chord (Transverse i j)) : ℝ :=
  β * c.radius * ⟪c.axis,d.base⟫_ℝ

theorem axial_le (hβ : 0 ≤ β) (c d : Chord (Transverse i j)) :
    |axialCoupling β c d| ≤ planarCoupling β c d := by
  have hp : 0 ≤ planarCoupling β c d :=
    mul_nonneg (mul_nonneg hβ c.radius_pos.le) d.radius_pos.le
  rw [axialCoupling,abs_mul,abs_of_nonneg hp]
  apply mul_le_of_le_one_right hp
  simpa [c.unit,d.unit] using abs_real_inner_le_norm c.axis d.axis

theorem inner_chordSpin (h : i ≠ j) (β : ℝ) (c d : Chord (Transverse i j))
    (z y : Rotor) :
    β * ⟪(chordSpin h c z).val,(chordSpin h d y).val⟫_ℝ =
      β * ⟪c.base,d.base⟫_ℝ + bondEnergy (planarCoupling β c d) (axialCoupling β c d) z y +
      (endpointField β c d * axis z + endpointField β d c * axis y) := by
  rw [inner_split h,proj_chordSpin,proj_chordSpin,coord_chordSpin,coord_chordSpin,map_mul,
    Complex.conj_ofReal,mul_mul_mul_comm (c.radius : ℂ),← Complex.ofReal_mul,Complex.re_ofReal_mul]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    bondEnergy,axialCoupling,planarCoupling,endpointField]
  rw [real_inner_comm d.axis c.base]
  ring

variable [Fintype V]

open scoped Classical in
def localField {E : Type} [Fintype E] (l r : E → V) (a b : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if v = l e then a e else 0) + if v = r e then b e else 0)

theorem sum_localField {E : Type} [Fintype E] (l r : E → V) (a b : E → ℝ) (m : V → ℝ) :
    (∑ v, localField l r a b v * m v) = ∑ e, (a e * m (l e) + b e * m (r e)) := by
  classical
  simp only [localField,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [add_mul,ite_mul,Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
