module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A translated inversion sends the disk to the upper half-plane. Both endpoint images lie on its boundary apart from the inversion pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

variable {p q w z : ℂ}

def ray (p z : ℂ) := -I * conj p * Corner.flip (z-p)

def develop (p q z : ℂ) := dist p q • (ray p z - ray p q)

private theorem axis_re (hp : ‖p‖ = 1) (z : ℂ) :
    2*(conj p * (z-p)).re = ‖z‖^2 - 1 - ‖z-p‖^2 := by
  have hp' : p.re*p.re + p.im*p.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hp,one_pow]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [hp']

theorem ray_re (p z : ℂ) : (ray p z).re = (conj p * (z-p)).im / ‖z-p‖^2 := by
  rw [ray,flip_eq,mul_assoc,mul_smul_comm,mul_smul_comm,Complex.smul_re,smul_eq_mul,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,div_eq_inv_mul]

theorem ray_im (p z : ℂ) : (ray p z).im = -(conj p * (z-p)).re / ‖z-p‖^2 := by
  rw [ray,flip_eq,mul_assoc,mul_smul_comm,mul_smul_comm,Complex.smul_im,smul_eq_mul,
    neg_mul,Complex.neg_im,Complex.I_mul_im,div_eq_inv_mul]

theorem ray_unit (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ p) : (ray p q).im = 1/2 := by
  have hs := sub_ne_zero.mpr hne
  rw [ray_im,div_eq_iff (by positivity)]
  have he := axis_re hp q
  rw [hq] at he
  linarith only [he]

theorem develop_above (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) (z : ℂ) :
    develop p q z ∈ above 0 ↔ z ∈ ball 0 1 := by
  rw [mem_ball_zero_iff]
  change 0 < (develop p q z).im ↔ _
  rw [develop,Complex.smul_im,smul_eq_mul,mul_pos_iff_of_pos_left (dist_pos.mpr hne),
    Complex.sub_im,ray_unit hp hq hne.symm,sub_pos]
  by_cases h : z = p
  · simp [h,ray,flip_zero,hp]
  have hs := sub_ne_zero.mpr h
  rw [ray_im,lt_div_iff₀ (by positivity),← sq_lt_sq₀ (norm_nonneg z) zero_le_one]
  constructor <;> intro ht <;> linarith only [ht,axis_re hp z]

theorem develop_real (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q)
    (hw : ‖w‖ = 1) (hwp : w ≠ p) : (develop p q w).im = 0 := by
  rw [develop,Complex.smul_im,Complex.sub_im,ray_unit hp hw hwp,
    ray_unit hp hq hne.symm,sub_self,smul_zero]

theorem develop_pos (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q)
    (hw : ‖w‖ = 1) (hwp : w ≠ p) : 0 < (develop p q w).re ↔ w ∈ arc p q := by
  have he (z : ℂ) (hz : ‖z‖ = 1) : ‖z-p‖^2 = -2*(conj p * (z-p)).re := by
    have h := axis_re hp z
    rw [hz] at h
    linarith
  have hi : (conj p * (w-p) * conj (conj p * (q-p))).im = ((w-p)*conj (q-p)).im := by
    have hp' : p.re*p.re + p.im*p.im = 1 := by
      rw [← Complex.normSq_apply,← Complex.sq_norm,hp,one_pow]
    have hx (a b : ℂ) : (conj p * a * conj (conj p * b)).im =
        (p.re*p.re + p.im*p.im) * (a * conj b).im := by
      simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re]
      ring
    rw [hx,hp',one_mul]
  have hn := sub_ne_zero.mpr hne.symm
  have hn' := sub_ne_zero.mpr hwp
  change _ ↔ ((w-p)*conj (q-p)).im < 0
  rw [develop,Complex.smul_re,smul_eq_mul,mul_pos_iff_of_pos_left (dist_pos.mpr hne),
    Complex.sub_re,sub_pos,ray_re,ray_re,div_lt_div_iff₀ (by positivity) (by positivity),
    he w hw,he q hq,← hi]
  conv_rhs => rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  constructor <;> intro ht <;> linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
