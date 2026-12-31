module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflection in the equator interchanges the two polar tips.
It preserves the turned half planes as well as the horizontal
coordinate on the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real Metric
open Pivot (spin swing)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

def J := Corner.circle 0 2

theorem J_zero : J 0 = 0 := by simp [J,Corner.circle,Corner.flip_zero]

theorem J_twice (z : ℂ) : J (J z) = z := Disk.circle_twice _ two_pos z

theorem J_bijective : Function.Bijective J := Function.Involutive.bijective J_twice

theorem J_image (A : Set ℂ) : J '' A = J ⁻¹' A := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,J_twice]
  exact fun h => ⟨_,h,J_twice z⟩

theorem J_open {A : Set ℂ} (h : IsOpen A) (hn : 0 ∉ A) : IsOpen (J '' A) :=
  Disk.Rotation.circle_open h hn two_pos

theorem J_formula (z : ℂ) : J z = (4/‖z‖^2 : ℝ) • z := by
  rw [J,Corner.circle,sub_zero,zero_add,Corner.flip_eq,smul_smul,div_eq_mul_inv]
  norm_num

theorem J_norm (z : ℂ) : ‖J z‖ = 4 / ‖z‖ := by
  rw [J,Corner.circle,sub_zero,zero_add,norm_smul,Corner.flip_norm,div_eq_mul_inv]
  norm_num

theorem J_re (z : ℂ) : (J z).re = 4*z.re/‖z‖^2 := by
  rw [J_formula,Complex.smul_re,smul_eq_mul,div_mul_eq_mul_div]

theorem J_im (z : ℂ) : (J z).im = 4*z.im/‖z‖^2 := by
  rw [J_formula,Complex.smul_im,smul_eq_mul,div_mul_eq_mul_div]

theorem J_spin (t : ℝ) (z : ℂ) : J (spin t z) = spin t (J z) := by
  rw [J_formula,Pivot.spin_norm,J_formula,spin,spin,mul_smul_comm]

theorem J_bottom (z : ℂ) : J z ∈ bottom ↔ z ∈ bottom := by
  by_cases hz : z = 0
  · rw [hz,J_zero]
  change (J z).im < 0 ↔ z.im < 0
  rw [J_im,div_lt_iff₀ (by positivity),zero_mul]
  constructor <;> intro h <;> linarith only [h]

theorem J_swing (t : ℝ) (z : ℂ) : J z ∈ swing bottom t ↔ z ∈ swing bottom t := by
  rw [swing,mem_preimage,← J_spin,J_bottom]
  rfl

theorem J_roof (z : ℂ) : J z ∈ roof ↔ z ∈ roof := J_swing turn z

theorem J_stereo (z : ℂ) : Biarc.stereo (J z) 1 = Biarc.stereo z 1 := by
  by_cases hz : z = 0
  · rw [hz,J_zero]
  rw [Biarc.stereo_one,Biarc.stereo_one,J_re,J_norm]
  have hn := norm_pos_iff.mpr hz
  field_simp
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

def Exchanges (G : Ground H) (u : Motion H) :=
  ∀ A : Set ℂ, IsOpen A → 0 ∉ A → conjugate u (planeNet G.net A) = planeNet G.net (J '' A)

theorem exchange (hg : Disk.Great G ξ) :
    ∃ u : Motion H, (∀ T, u (ξ T) = ξ T) ∧ Exchanges G u := by
  obtain ⟨u,_,h,h'⟩ := hg 0 two_pos (by norm_num)
  exact ⟨u,h,h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
