module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Spacelike
public import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Tactic.Ring

/-! The modular clock and the future-cone dilation act on
the time and spatial coordinates in the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Geometry.Pulse (plane)

variable (S : Space G T V) (h : Speed G T)

include S

theorem advance (s t : ℝ) (z : ℂ) :
    Carries G (conjugate (clock T s)) (event t z) (event (t+s) z) := by
  have he : event (t+s) z = event t z + s • unit := by
    ext <;> simp only [event,ofSpaceTime,unit,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [he]
  exact Carries.covariant (f := fun p : Point => p + s • unit)
    (continuous_id.add continuous_const)
    (fun A _ => translate_eq S.covariant (s • unit) A) _

theorem scale (hr : 0 < r) (t : ℝ) (z : ℂ) :
    Carries G (conjugate (scaling h (log r))) (event t z) (event (r*t) (r • z)) := by
  have he : event (r*t) (r • z) = exp (log r) • event t z := by
    rw [Real.exp_log hr]
    ext <;> simp only [event,ofSpaceTime,Prod.smul_fst,Prod.smul_snd,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  rw [he]
  exact Carries.covariant (f := fun p : Point => exp (log r) • p)
    (Homeomorph.smulOfNeZero (exp (log r)) (Real.exp_pos _).ne' : Point ≃ₜ Point).continuous
    ((h.dilates S).image (log r)) _

theorem translate_flip (K : Kinematics G) (hc : Corner.Circles G)
    (hz : z ≠ 0) (ht : |t| < ‖Corner.flip z‖) :
    Carries G (conjugate (turn (inversion h) (clock T t))) (plane z)
      (event (-t/(‖Corner.flip z‖^2-t^2)) ((‖Corner.flip z‖^2-t^2)⁻¹ • Corner.flip z)) := by
  have hx := advance S t 0 (Corner.flip z)
  rw [event_plane,zero_add] at hx
  exact Carries.reflected (horizontal h hc hz) hx (spacelike K S h hc ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
