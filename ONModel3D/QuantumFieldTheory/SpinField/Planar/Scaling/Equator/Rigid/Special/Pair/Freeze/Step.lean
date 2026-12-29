module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Step

/-! The displacement and the support of the local test have separate
radii. Both telescoping paths stay in the displacement box. Only the
bound on their mixed differences uses the full support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox step central rate cost)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_sub shift_shift shift_zero)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r s : ℕ} {X : Observable}

open Displacement (remainder remainder_zero remainder_diff path_le second)

private theorem short_remainder (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν q X)
    (hr : 0 < r) (hq : r ≤ q) (hs : 8*q ≤ s) {u : Site} (hu : u ∈ box r) :
    mirror ν (remainder u X) s ≤ cost * ((r:ℝ)/s)^2 * mirror ν X (s/2) := by
  let B := (rate / s)^2 * mirror ν X (s/2)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (mirror_nonneg ..)
  have large {v : Site} (hv : v ∈ box r) : v ∈ box q :=
    mem_box_norm.mpr ((mem_box_norm.mp hv).trans (by exact_mod_cast hq))
  have hstep (v : Site) (hv : v ∈ box r) (i : Fin 3) :
      mirror ν (remainder (v + step i) X - remainder v X) s ≤ 3 * r * B := by
    rw [remainder_diff]
    let Y := incr (step i) X
    have hy := hX.difference hν i
    have hF (w : Site) (hw : w ∈ box r) : InBox ν s (shift w Y) :=
      (hy.move hν hw).enlarge (by omega)
    have he (w : Site) (hw : w ∈ box r) (j : Fin 3) (_ : w + step j ∈ box r) :
        mirror ν (shift (w + step j) Y - shift w Y) s ≤ B := by
      rw [← shift_shift,← shift_sub]
      exact second hν hX (hr.trans_le hq) hs (large hw) i j
    simpa only [shift_zero] using path_le hν hF hB he hv
  have hF (w : Site) (hw : w ∈ box r) : InBox ν s (remainder w X) :=
    (hX.remainder hν (hr.trans_le hq) (large hw)).enlarge (by omega)
  have ht := path_le hν hF (B := 3 * r * B) (by positivity)
    (fun w hw i _ => hstep w hw i) hu
  rw [remainder_zero,sub_zero] at ht
  exact ht.trans_eq (by unfold B cost; ring)

private theorem centered_expansion (r : ℕ) (i : Fin 3) (X : Observable) :
    incr (stride r i) X - (r:ℝ) • central i X =
      Displacement.remainder (stride r i) X +
        ((r:ℝ)/2) • shift (-step i) (incr (step i) (incr (step i) X)) := by
  have hl : Displacement.linearPart (stride r i) X = (r:ℝ) • incr (step i) X := by
    rw [Displacement.linearPart,Finset.sum_eq_single i]
    · simp [stride]
    · intro j _ h
      simp [stride,Pi.single_eq_of_ne h]
    · simp
  rw [Displacement.remainder,hl,Displacement.central_eq]
  let Y := incr (step i) X
  have he : shift (-step i) (incr (step i) Y) = Y - shift (-step i) Y := by
    rw [incr,shift_sub,shift_shift,neg_add_cancel,shift_zero]
  rw [he,incr]
  module

theorem long_stride_error (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν q X)
    (hr : 0 < r) (hq : r ≤ q) (hs : 8*q ≤ s) (i : Fin 3) :
    mirror ν (incr (stride r i) X - (r:ℝ) • central i X) s ≤
      2*cost*((r:ℝ)/s)^2 * mirror ν X (s/2) := by
  have hn := Displacement.negative_mem i
  have hn' : -step i ∈ box q :=
    mem_box_norm.mpr ((mem_box_norm.mp hn).trans (by exact_mod_cast (hr.trans_le hq)))
  have hu := stride_mem r i
  have hl := (hX.remainder hν (hr.trans_le hq) (u := stride r i)
    (mem_box_norm.mpr ((mem_box_norm.mp hu).trans (by exact_mod_cast hq)))).enlarge
      (by omega : q+q ≤ s)
  have hm := (((hX.difference hν i).difference hν i).move hν hn).enlarge
    (by omega : q+1+1+1 ≤ s)
  rw [centered_expansion]
  refine (Displacement.add_le hν hl (hm.smul _)).trans ?_
  rw [Shell.mirror_smul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/2)]
  refine (add_le_add (short_remainder hν hX hr hq hs hu)
    (mul_le_mul_of_nonneg_left (second hν hX (hr.trans_le hq) hs hn' i i)
      (by positivity : 0 ≤ (r:ℝ)/2))).trans ?_
  rw [← mul_assoc _ _ (mirror ..),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mirror_nonneg ..)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold cost
  rw [div_pow,div_pow]
  have h : (r:ℝ)/2 ≤ 9*r^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ rate ^ 2 / (s:ℝ) ^ 2 by positivity)
  refine (add_le_add le_rfl hh).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
