module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Major
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Under inversion about one contact the two disks become half-planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

namespace Lens

def fan (a p q z : ℂ) := -I*conj (p-a)*(Corner.flip (z-p) - Corner.flip (q-p))

private theorem contact (a p z : ℂ) :
    2*(conj (p-a)*(z-p)).re = dist z a ^ 2 - dist p a ^ 2 - dist z p ^ 2 := by
  simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem image_height (a p z : ℂ) :
    (-I*conj (p-a)*Corner.flip (z-p)).im =
      -(conj (p-a)*(z-p)).re / dist z p ^ 2 := by
  rw [flip_eq,mul_assoc,mul_smul_comm,mul_smul_comm,Complex.smul_im,smul_eq_mul,
    neg_mul,Complex.neg_im,Complex.I_mul_im,div_eq_inv_mul,dist_eq_norm]

theorem faces (hpa : dist p a = r) (hqa : dist q a = r)
    (hne : p ≠ q) :
    0 < (fan a p q z).im ↔ z ∈ ball a r := by
  have hr : 0 ≤ r := dist_nonneg.trans_eq hpa
  have hf := contact a p q
  have hg := contact a p z
  rw [hpa,hqa] at hf
  rw [hpa] at hg
  have hd : 0 < dist q p := dist_pos.mpr hne.symm
  have hx : -(conj (p-a)*(q-p)).re / dist q p ^ 2 = 1/2 := by
    rw [div_eq_iff (by positivity)]
    linarith only [hf]

  rw [fan,mul_sub,Complex.sub_im,image_height,image_height,hx,sub_pos]
  by_cases hz : z = p
  · subst z
    simp [mem_ball,hpa]
  have hu : 0 < dist z p := dist_pos.mpr hz
  rw [lt_div_iff₀
    (by positivity),mem_ball,← sq_lt_sq₀ dist_nonneg hr]
  constructor <;> intro ht <;> linarith only [hg,ht]

theorem side (hpb : dist p b = s) (hqb : dist q b = s)
    (hne : p ≠ q) (ha : p ≠ a) :
    (turn p a b).im * (fan a p q z).re < (turn p a b).re * (fan a p q z).im ↔ z ∈ ball b s := by
  have he : conj (turn p a b) * fan a p q z =
      (‖p-a‖^2:ℝ) • fan b p q z := by
    rw [turn,map_mul,starRingEnd_self_apply,Complex.real_smul,Complex.sq_norm,
      ← Complex.mul_conj]
    simp only [fan]
    ring
  have hm := congrArg Complex.im he
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.smul_im,smul_eq_mul] at hm
  rw [← faces hpb hqb hne (z := z),← mul_pos_iff_of_pos_left (sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr ha)))]
  constructor <;> intro ht <;> linarith only [ht,hm]

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
