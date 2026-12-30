module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Order
import Mathlib.Tactic.Linarith

/-! Ordered rapidity coordinates give the required sign on the whole
spectral cone. At the two real-time edges the phase is purely imaginary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open QFTInfra.Foundation OSReconstruction
open UniqueCFT.GNS (flatPoint)
open UniqueCFT.Modular.Bisognano (spectral)

variable {n : ℕ} {z : ℂ} {x y : Point 2}

private theorem forward (hp : 0 < x 0 + x 1) (hm : 0 < x 0 - x 1) (ht : x 2 = 0) :
    InOpenForwardCone 2 x := by
  refine ⟨by linarith only [hp,hm],?_⟩
  rw [MinkowskiSpace.minkowskiNormSq_decomp]
  simp only [MinkowskiSpace.spatialNormSq,Fin.sum_univ_two]
  change -(x 0)^2 + ((x 1)^2 + (x 2)^2) < 0
  rw [ht]
  nlinarith only [mul_pos hp hm]

theorem imaginary_forward (hz : z ∈ band) (he : 0 < (exp z).im) (hx : narrow x) :
    InOpenForwardCone 2 (imaginary z x) :=
  forward ((mul_pos (low_pos hx) he).trans_le (plus_bound hz hx).1)
    ((mul_pos (low_pos hx) he).trans_le (minus_bound hz hx).1) (imaginary_two z x)

theorem imaginary_step (hz : z ∈ band) (he : 0 < (exp z).im)
    (hx : narrow x) (hy : narrow y) (hxy : high x < low y) :
    InOpenForwardCone 2 (imaginary z y - imaginary z x) := by
  have ha := mul_lt_mul_of_pos_right hxy he
  refine forward ?_ ?_ ?_
  · rw [Pi.sub_apply,Pi.sub_apply]
    linarith only [(plus_bound hz hx).2,(plus_bound hz hy).1,ha]
  · rw [Pi.sub_apply,Pi.sub_apply]
    linarith only [(minus_bound hz hx).2,(minus_bound hz hy).1,ha]
  · rw [Pi.sub_apply,imaginary_two,imaginary_two,sub_zero]

theorem forward_order {u : Config 2 n} (h : Ordered u) (hz : z ∈ band) (he : 0 < (exp z).im) :
    (fun i => imaginary z (u i)) ∈ ForwardConeAbs 2 n := by
  intro i
  dsimp only
  split
  · simpa only [Pi.zero_apply,sub_zero] using imaginary_forward hz he (h.small i)
  · rename_i hi
    let j : Fin n := ⟨i.val-1,by omega⟩
    have hj : j < i := by change i.val-1 < i.val; omega
    exact imaginary_step hz he (h.small j) (h.small i) (h.apart _ _ hj)

theorem angle_sign (hz : z ∈ band) {s : ℝ} (hs : 0 < s) {p u : Flat (n * (2+1))}
    (hp : p ∈ spectral n) (hx : Ordered (flatPoint u)) :
    (angle (s * I) z p u).re ≤ 0 := by
  rw [angle_sum,mul_assoc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,I_mul_re]
  refine mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr ?_)
  simp only [im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  change 0 ≤ ∑ i, ∑ j, flatPoint p i j * imaginary z (flatPoint u i) j
  rcases (band_bound hz).2.1.eq_or_lt with he|he
  · simp only [fun i => imaginary_zero hz (hx.small i) he.symm,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,le_refl]
  have h := hp _ ⟨_,forward_order hx hz he,rfl⟩
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type] at h
  simp only [flattenCLEquivReal_apply,Equiv.symm_apply_apply] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
