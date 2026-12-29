module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete

/-! The two five-hole rectangle laws imply a ratio identity on the old four-hole phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {P : Fin 4 → Measure Y} {ℓ : Fin 4 → Y → ℕ} {t : Table}

/-- The horizontal split carries slot 1 with the first inner coordinate.
The vertical split carries slot 2 with it. -/
def CrossRule (t : Table) (high : Bool) (b00 b01 b10 b11 : Atom P ℓ 0) : Prop :=
  ∀ (l l' : Atom P ℓ 1) (k k' : Atom P ℓ 2) (d d' : Atom P ℓ 3),
    discrete t b00 l k d →
    discrete t b01 (if high then l' else l) (if high then k else k') d' →
    discrete t b10 (if high then l else l') (if high then k' else k) d →
    discrete t b11 l' k' d'

private theorem pair_ratio {G : Type*} [CommGroup G] {a b l l' k d : G}
    (ha : a * l * k * d = 1) (hb : b * l' * k * d = 1) :
    a * b⁻¹ = l' * l⁻¹ := by
  have he : a * l = b * l' := mul_right_cancel (mul_right_cancel (ha.trans hb.symm))
  have h : a = b * l' * l⁻¹ := eq_mul_inv_iff_mul_eq.mpr he
  rw [h]
  calc
    _ = (l' * l⁻¹) * (b * b⁻¹) := by ac_rfl
    _ = _ := by simp only [mul_inv_cancel, mul_one]

private theorem row_phase {z : Phase} (hz : Respects t z)
    {a : Atom P ℓ 0} {b : Atom P ℓ 1} {c : Atom P ℓ 2} {d : Atom P ℓ 3}
    (h : discrete t a b c d) : z 0 a.val * z 1 b.val * z 2 c.val * z 3 d.val = 1 :=
  hz ![a.val,b.val,c.val,d.val] h

theorem cross [∀ i, IsProbabilityMeasure (P i)]
    (H : UniqueCompletion (discrete (P := P) (ℓ := ℓ) t)) {z : Phase} (hz : Respects t z)
    (high : Bool) (b00 b01 b10 b11 : Atom P ℓ 0) (hrect : CrossRule t high b00 b01 b10 b11) :
    z 0 b00.val * (z 0 b10.val)⁻¹ = z 0 b01.val * (z 0 b11.val)⁻¹ := by
  let l := (atom_nonempty (P := P) (ℓ := ℓ) 1).some
  let k := (atom_nonempty (P := P) (ℓ := ℓ) 2).some
  obtain ⟨d,hd⟩ := (H.fourth b00 l k).exists
  obtain ⟨d',hd'⟩ := (H.fourth b01 l k).exists
  cases high with
  | false =>
    obtain ⟨l',hl'⟩ := (H.second b10 k d).exists
    have h₄ := hrect l l' k k d d' hd hd' hl'
    exact (pair_ratio (row_phase hz hd) (row_phase hz hl')).trans
      (pair_ratio (row_phase hz hd') (row_phase hz h₄)).symm
  | true =>
    obtain ⟨k',hk'⟩ := (H.third b10 l d).exists
    have h₄ := hrect l l k k' d d' hd hd' hk'
    have hswap (a b c d : Circle) : a * b * c * d = a * c * b * d := by ac_rfl
    have h₁ := (hswap _ _ _ _).symm.trans (row_phase hz hd)
    have h₂ := (hswap _ _ _ _).symm.trans (row_phase hz hd')
    have h₃ := (hswap _ _ _ _).symm.trans (row_phase hz hk')
    have h₄' := (hswap _ _ _ _).symm.trans (row_phase hz h₄)
    exact (pair_ratio h₁ h₃).trans (pair_ratio h₂ h₄').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
