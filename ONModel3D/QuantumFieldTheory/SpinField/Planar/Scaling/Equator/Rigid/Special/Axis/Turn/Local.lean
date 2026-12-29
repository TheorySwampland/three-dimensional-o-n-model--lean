module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Flow
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import Mathlib.Tactic.Ring

/-! The ordinary wedge action on the net in physical event coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge Set

theorem location_lorentz (s : ℝ) (p : Event) :
    Margin.location 0 (lorentz s p) = boost (Real.exp s) (Margin.location 0 p) := by
  simpa only [Margin.location,zero_add,lorentz_time,lorentz_longitudinal,lorentz_transverse,mul_comm]
    using (boost_ofSpaceTime s p.1 (p.2 0) (p.2 1)).symm

theorem location_flip (p : Event) : Margin.location 0 (flip p) = reflect (Margin.location 0 p) := by
  simp only [Margin.location,zero_add,flip_time,flip_longitudinal,flip_transverse,ofSpaceTime,reflect]
  ext <;> ring

theorem location_lorentz_image (s : ℝ) (U : Set Event) :
    Margin.location 0 '' (lorentz s '' U) = boost (Real.exp s) '' (Margin.location 0 '' U) := by
  simp only [image_image,location_lorentz]

theorem location_flip_image (U : Set Event) :
    Margin.location 0 '' (flip '' U) = reflect '' (Margin.location 0 '' U) := by
  simp only [image_image,location_flip]

private theorem reflect_image_eq_preimage (V : Region) : reflect '' V = reflect ⁻¹' V := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa [reflect] using hq
  · intro hp
    exact ⟨reflect p,hp,by simp [reflect]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E}

/-- The ordinary wedge boost in the coordinates of a physical open region. -/
theorem location_boost_covariant (K : Kinematics G) (s : ℝ) {U : Set Event}
    (hU : IsOpen (Margin.location 0 '' U)) :
    conjugate (boostAt G.vacuum (G.net.cut 0) (Real.exp s)) (G.net.alg (Margin.location 0 '' U)) =
      G.net.alg (Margin.location 0 '' (lorentz s '' U)) := by
  rw [K.boost_image _ (Real.exp_pos _) _ hU, ← location_lorentz_image]

/-- The ordinary wedge modular conjugation in the same event coordinates. -/
theorem location_mirror_covariant (K : Kinematics G) {U : Set Event}
    (hU : IsOpen (Margin.location 0 '' U)) :
    (mirror G.base).image (G.net.alg (Margin.location 0 '' U)) =
      G.net.alg (Margin.location 0 '' (flip '' U)) := by
  rw [K.mirror_image _ hU, ← reflect_image_eq_preimage, ← location_flip_image]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
