module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Read

/-! The same reflected vacuum vectors realize the joint trace
spectrum. Only equal-height transverse displacements require
rotation covariance. All added time gaps follow by translation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory
open Critical.Rotation (Plane orbit orbitOffset orbitOffset_val orbit_gram coefficient EnergyPoint)
open NonGaussian.Harmonic.Magnetic (length length_pos)
open NonGaussian.Harmonic.Spectrum (Law place place_time)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {C : ℝ}
    {A : FieldLaw 2 → ℝ}

def Spherical (h : Bounds B F C) : Prop :=
  ∀ d > (0:ℝ), ∀ y : Plane, coefficient (B.mirrors.axis 0) (h.leg (d/2)) 0 y =
    (‖h.leg (length (place d y)/2)‖^2 : ℝ)

private theorem transverse {t : ℝ} (ht : 0 ≤ t) (x : B.Space) (y : Plane) :
    orbit (B.mirrors.axis 0) 0 y (B.time t x) = orbit (B.mirrors.axis 0) t y x := by
  have he : orbitOffset 0 0 y + orbitOffset 0 t 0 = orbitOffset 0 t y := by
    apply Subtype.ext
    change (orbitOffset 0 0 y).val + (orbitOffset 0 t 0).val = _
    rw [orbitOffset_val 0 le_rfl,orbitOffset_val 0 ht,orbitOffset_val 0 ht,
      zero_smul,zero_add,map_zero,add_zero,add_comm]
  rw [Reflection.time,orbit,orbit,← (B.mirrors.axis 0).translate_add,he]
  rfl

theorem Spherical.coeff {h : Bounds B F C} (hs : Spherical h) {d t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (y : Plane) :
    coefficient (B.mirrors.axis 0) (h.leg (d/2)) t y =
      (‖h.leg (length (place (d+t) y)/2)‖^2 : ℝ) := by
  rw [← hs (d+t) (add_pos_of_pos_of_nonneg hd ht) y]
  have hp : 0 ≤ t/2 := by positivity
  conv_rhs =>
    rw [coefficient,add_div,← h.leg_time (half_pos hd) hp,transverse hp,
      Reflection.time,orbit_gram _ _ hp hp,sub_zero,add_halves]

theorem Spherical.joint {h : Bounds B F C} (hs : Spherical h)
    (ha : ∀ r > (0:ℝ), ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * A (action (Real.log r) Q)) :
    ∃ σ : Measure EnergyPoint, Law (kernel A Q) σ := by
  apply NonGaussian.Harmonic.Spectrum.undelay
  intro d hd
  obtain ⟨ρ,hρ⟩ := Equator.Rigid.Packet.exists_measure (B.mirrors.axis 0) (h.leg (d/2))
  refine ⟨ρ,hρ.in_cone B.mirrors,?_⟩
  intro t ht y
  have hp : place (d+t) y ≠ 0 := by
    intro he
    have he' := congrFun he 0
    rw [place_time,Pi.zero_apply] at he'
    exact (add_pos_of_pos_of_nonneg hd ht).ne' he'
  rw [hρ.coeff _ ht,hs.coeff hd ht,ha _ (length_pos hp),kernel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
