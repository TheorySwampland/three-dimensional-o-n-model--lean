module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two inversions about the origin, separated by a unit time
translation, take the punctured open disk onto the signed hyperboloid
after the prescribed dilation and shift. -/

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

open UniqueCFT.Geometry.Pulse (plane)
open Corner (Circles)
open Twist

private theorem return_point (hs : |σ| = 1) (hz : z ≠ 0) (hb : ‖z‖ < 1) (u : ℝ) :
    event (2*u*(-(-σ)/(‖Corner.flip z‖^2-(-σ)^2))+σ*u)
      ((2*u) • ((‖Corner.flip z‖^2-(-σ)^2)⁻¹ • Corner.flip z)) =
        event (Sheet.inverse σ u z).1 (Sheet.inverse σ u z).2 := by
  have h₁ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have h₂ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h₃ : 0 < 1-‖z‖^2 := by nlinarith only [hb,h₂]
  have he : ‖z‖⁻¹^2 - 1 = (1-‖z‖^2)/‖z‖^2 := by field_simp
  rw [neg_neg,neg_sq,h₁,Corner.flip_norm,he,Corner.flip_eq,smul_smul,smul_smul]
  simp only [Sheet.inverse]
  congr 1
  · field_simp
    ring
  congr 1
  field_simp

variable (K : Kinematics G) (S : Space G T V) (h : Speed G T)

include K S

theorem chart_carries (hc : Circles G) (hs : |σ| = 1) (hu : 0 < u)
    (hz : z ≠ 0) (hb : ‖z‖ < 1) :
    Carries G (conjugate (chart h σ u)) (plane z)
      (event (Sheet.inverse σ u z).1 (Sheet.inverse σ u z).2) := by
  have ht : |-σ| < ‖Corner.flip z‖ := by
    rw [abs_neg,hs,Corner.flip_norm]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hb
  rw [← return_point hs hz hb]
  exact ((advance S _ _ _).mul (scale S h (r := 2*u) (by positivity) _ _)).mul
    (translate_flip S h K hc hz ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
