module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Commute
import Mathlib.Tactic.Ring

/-! The future cone is invariant under spatial rotation. Its modular
group thus commutes with both the frame rotations and the wedge
boost, also for the inverse Lorentz motion. -/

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

open UniqueCFT.Cap (rotate rotate_mem_image_iff)
open UniqueCFT.Geometry.Pulse (position time)
open Rigid.Special.Axis.Dilation (forward forward_open dilation_commute)
open Rigid.Special.WallFilter.Cone (wedge_dilation)

variable (S : Space G T V) (h : Speed G T) {C R : ℝ}

include S

theorem rotation_scale (a t : ℝ) : Commute (V a) (scaling h t) := by
  have hi : conjugate (V a) (G.net.alg forward) = G.net.alg forward := by
    rw [(S.turn a).image _ forward_open]
    congr 1
    ext p
    obtain ⟨q,rfl⟩ := (rotate a).surjective p
    rw [rotate_mem_image_iff]
    change _ ↔ ‖position (rotate a q)‖ < time (rotate a q)
    rw [rotate,UniqueCFT.GNS.Spectrum.SpatialRotation.time_turn,
      UniqueCFT.GNS.Spectrum.SpatialRotation.position_turn,LinearIsometryEquiv.norm_map]
    rfl
  exact LinearIsometryEquiv.ext (dilation_commute h.future (S.turn a).vacuum hi t)

theorem lorentz_scale (σ w a t : ℝ) : Commute (lorentz G V σ w a) (scaling h t) := by
  have he (r : ℝ) : Commute (boostAt G.vacuum (G.net.cut 0) r) (scaling h t) :=
    LinearIsometryEquiv.ext (wedge_dilation S h r t)
  exact ((rotation_scale S h _ t).mul_left (he _)).mul_left (rotation_scale S h _ t)

theorem normalized (hC : 0 < C) (hR : 0 < R) (σ w a : ℝ) :
    scaling h (log (1/C)) * (lorentz G V σ w a)⁻¹ * scaling h (log R) =
      (lorentz G V σ w a)⁻¹ * scaling h (log (R/C)) := by
  rw [((lorentz_scale S h σ w a _).inv_left).symm.eq,mul_assoc,← (scaling h).add,
    ← Real.log_mul (one_div_pos.mpr hC).ne' hR.ne',show 1/C*R = R/C by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
