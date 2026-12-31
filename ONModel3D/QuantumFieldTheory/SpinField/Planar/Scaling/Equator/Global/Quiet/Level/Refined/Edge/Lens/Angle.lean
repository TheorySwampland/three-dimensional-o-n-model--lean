module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two crossing angles have opposite signs. Their sine is controlled by the common chord. -/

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

def turn (p a b : ℂ) := conj (p-a)*(p-b)

theorem chord (hp : dist p a = r) (hq : dist q a = r) :
    2*(conj (q-p)*(p-a)).re = -‖q-p‖^2 := by
  have he : ‖q-p+(p-a)‖^2 = ‖p-a‖^2 := by
    rw [sub_add_sub_cancel,← dist_eq_norm,← dist_eq_norm,hp,hq]
  generalize q-p = w, p-a = u at *
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_im,Complex.conj_re] at he ⊢
  linarith only [he]

theorem chord_im (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s) (hne : p ≠ q) :
    2*(turn p a b).im = (conj (q-p)*(b-a)).im := by
  have hu := chord hpa hqa
  have hv := chord hpb hqb
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [turn,show b-a = (p-a)-(p-b) by ring]
  generalize q-p = w, p-a = u, p-b = v at *
  have he : ‖w‖^2 * (conj u*v).im = (conj (conj w*u)*(conj w*v)).im := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    ring
  apply mul_left_cancel₀ hn.ne'
  rw [mul_sub,Complex.sub_im]
  have hr : (conj (conj w*u)*(conj w*v)).im = (conj w*u).re * (conj w*v).im -
      (conj w*u).im * (conj w*v).re := by
    rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  linarith only [he,hr,congrArg (fun a => a*(conj w*v).im) hu,
    congrArg (fun a => a*(conj w*u).im) hv]

theorem swap (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s) (hne : p ≠ q) :
    (turn q a b).im = -(turn p a b).im := by
  have ha := chord_im hpa hpb hqa hqb hne
  have hb := chord_im hqa hqb hpa hpb hne.symm
  rw [← neg_sub q p,map_neg,neg_mul,Complex.neg_im] at hb
  linarith only [ha,hb]

theorem minor (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s) (hne : p ≠ q)
    (hd : dist p q ≤ C*h) (hr : r ≤ C) (hs : s ≤ C) :
    |(turn p a b).im| ≤ C^2*h := by
  have hm := Complex.abs_im_le_norm (conj (q-p)*(b-a))
  rw [← chord_im hpa hpb hqa hqb hne,abs_mul,abs_of_pos two_pos,norm_mul,
    Complex.norm_conj,← dist_eq_norm,← dist_eq_norm,dist_comm q p] at hm
  have hk : dist b a ≤ 2*C := by
    linarith only [dist_triangle b p a,dist_comm p b,hpa,hpb,hr,hs]
  linarith only [hm,mul_le_mul hd hk dist_nonneg (dist_nonneg.trans hd)]

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
