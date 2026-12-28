module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! A concrete generation of the three-dimensional orthogonal group.
Eliminate the last entry in the first column, then its middle entry,
and finally the last entry in the second column. -/

open Real Matrix

inductive Generated : Tensor → Prop
  | one : Generated 1
  | negative : Generated (-1)
  | turn {i j : Fin 3} (h : i < j) (t : ℝ) : Generated (planeFrame i j t)
  | mul {Q R : Tensor} : Generated Q → Generated R → Generated (Q * R)

theorem Generated.orthogonal {Q : Tensor} (h : Generated Q) : Q.transpose * Q = 1 := by
  induction h with
  | one => simp
  | negative => simp
  | turn h t => exact plane_orthogonal h.ne t
  | @mul Q R _ _ i₁ i₂ =>
    rw [transpose_mul,mul_assoc,← mul_assoc Q.transpose Q R,i₁,one_mul,i₂]

theorem Generated.transpose {Q : Tensor} (h : Generated Q) : Generated Q.transpose := by
  induction h with
  | one => rw [transpose_one]; exact .one
  | negative => rw [transpose_neg,transpose_one]; exact .negative
  | turn h t => rw [plane_transpose]; exact .turn h _
  | mul h₁ h₂ i₁ i₂ => rw [transpose_mul]; exact .mul i₂ i₁

private theorem angle {a b : ℝ} (h : a^2 + b^2 = 1) :
    ∃ t : ℝ, cos t = a ∧ sin t = b := by
  have hc := cos_arccos (show -1 ≤ a by nlinarith [sq_nonneg b])
    (show a ≤ 1 by nlinarith [sq_nonneg b])
  have hs : sin (arccos a) = |b| := by
    rw [sin_arccos,show 1-a^2=b^2 by linarith,sqrt_sq_eq_abs]
  rcases le_total 0 b with h | h
  · exact ⟨_,hc,hs.trans (abs_of_nonneg h)⟩
  refine ⟨-arccos a,by rw [cos_neg,hc],?_⟩
  rw [sin_neg,hs,abs_of_nonpos h,neg_neg]

private theorem annihilate {i j : Fin 3} (h : i < j) (v : Point 2) :
    ∃ t, plane i j t v j = 0 ∧ 0 ≤ plane i j t v i := by
  let a := v i
  let b := v j
  by_cases hz : a^2+b^2 = 0
  · refine ⟨0,?_,?_⟩
    · rw [plane_zero]
      change b = 0
      nlinarith [sq_nonneg a]
    rw [plane_zero]
    change 0 ≤ a
    nlinarith [sq_nonneg b]
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := Real.sqrt_pos.mpr ((by positivity : 0 ≤ a^2+b^2).lt_of_ne (Ne.symm hz))
  have he : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  obtain ⟨t,hc,hs⟩ := angle (a := a/r) (b := b/r) (by
    rw [div_pow,div_pow,← add_div,← he,div_self (pow_ne_zero _ hr.ne')])
  refine ⟨t,?_,?_⟩
  · rw [plane_right h.ne,hc,hs]
    change a/r*b-b/r*a = 0
    ring
  rw [plane_left h.ne,hc,hs]
  change 0 ≤ a/r*a+b/r*b
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact add_nonneg (div_nonneg (mul_self_nonneg _) hr.le)
    (div_nonneg (mul_self_nonneg _) hr.le)

private theorem reduce_column (Q : Tensor) {i j : Fin 3} (h : i < j) (k : Fin 3) :
    ∃ t, (planeFrame i j t * Q) j k = 0 ∧ 0 ≤ (planeFrame i j t * Q) i k := by
  obtain ⟨t,ht,ht'⟩ := annihilate h (Q.col k)
  refine ⟨t,?_,?_⟩
  · exact (congrFun (plane_mulVec i j t (Q.col k)) j).trans ht
  · exact ht'.trans_eq (congrFun (plane_mulVec i j t (Q.col k)) i).symm

private theorem unchanged (Q : Tensor) {i j k : Fin 3} (hi : k ≠ i) (hj : k ≠ j)
    (t : ℝ) (l : Fin 3) :
    (planeFrame i j t * Q) k l = Q k l :=
  (congrFun (plane_mulVec i j t (Q.col l)) k).trans (plane_other hi hj _ _)

private theorem triangular {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (h₀ : Q 1 0 = 0) (h₁ : Q 2 0 = 0) (h₂ : Q 2 1 = 0)
    (hp : 0 ≤ Q 0 0) (hp' : 0 ≤ Q 1 1) : Generated Q := by
  have he (i j : Fin 3) :
      Q 0 i * Q 0 j + Q 1 i * Q 1 j + Q 2 i * Q 2 j = if i = j then 1 else 0 := by
    have h : (Q.transpose * Q) i j = (1:Tensor) i j := congrArg (fun M : Tensor => M i j) hQ
    rw [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] at h
    exact h
  have h00 : Q 0 0 = 1 := by
    have h : Q 0 0 ^ 2 = 1 := by simpa [h₀,h₁,sq] using he 0 0
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [hp])
  have h01 : Q 0 1 = 0 := by simpa [h00,h₀,h₁] using he 0 1
  have h02 : Q 0 2 = 0 := by simpa [h00,h₀,h₁] using he 0 2
  have h11 : Q 1 1 = 1 := by
    have h : Q 1 1 ^ 2 = 1 := by simpa [h01,h₂,sq] using he 1 1
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [hp'])
  have h12 : Q 1 2 = 0 := by simpa [h01,h₂,h11] using he 1 2
  have h22 : Q 2 2 ^ 2 = 1 := by simpa [h02,h12,sq] using he 2 2
  rcases sq_eq_one_iff.mp h22 with h22 | h22
  · have h : Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [one_apply,h₀,h₁,h₂,h00,h01,h02,h11,h12,h22]
    rw [h]
    exact .one
  have h : Q = (-1:Tensor) * planeFrame 0 1 π := by
    rw [neg_mul,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planeFrame,one_apply,Matrix.single_apply,h₀,h₁,h₂,h00,h01,h02,h11,h12,h22]
  rw [h]
  exact .mul .negative (.turn (by decide) _)

private theorem plane_back {Q : Tensor} {i j : Fin 3} (h : i < j) (t : ℝ)
    (ht : Generated (planeFrame i j t * Q)) : Generated Q := by
  have he := ((Generated.turn h t).transpose).mul ht
  rw [← Matrix.mul_assoc,plane_orthogonal h.ne,one_mul] at he
  exact he

private theorem plane_product {Q : Tensor} {i j : Fin 3} (h : i < j) (t : ℝ)
    (hQ : Q.transpose * Q = 1) :
    (planeFrame i j t * Q).transpose * (planeFrame i j t * Q) = 1 := by
  rw [transpose_mul,mul_assoc,← Matrix.mul_assoc _ (planeFrame i j t) Q,
    plane_orthogonal h.ne,one_mul,hQ]

theorem generated {Q : Tensor} (hQ : Q.transpose * Q = 1) : Generated Q := by
  have h01 : (0:Fin 3) < 1 := by decide
  have h12 : (1:Fin 3) < 2 := by decide
  obtain ⟨t,h₀,_⟩ := reduce_column Q h12 0
  let A := planeFrame 1 2 t * Q
  obtain ⟨s,h₁,hp⟩ := reduce_column A h01 0
  let B := planeFrame 0 1 s * A
  have h₂ : B 2 0 = 0 :=
    (unchanged A (by decide : (2:Fin 3) ≠ 0) (by decide : (2:Fin 3) ≠ 1) s 0).trans h₀
  obtain ⟨r,h₃,hp'⟩ := reduce_column B h12 1
  refine plane_back h12 t (plane_back h01 s (plane_back h12 r ?_))
  refine triangular (plane_product h12 r (plane_product h01 s (plane_product h12 t hQ)))
    ?_ ?_ h₃ ?_ hp'
  · change (planeFrame 1 2 r).mulVec (B.col 0) 1 = 0
    rw [plane_mulVec,plane_left h12.ne,show B.col 0 1 = 0 from h₁,
      show B.col 0 2 = 0 from h₂,mul_zero,mul_zero,add_zero]
  · change (planeFrame 1 2 r).mulVec (B.col 0) 2 = 0
    rw [plane_mulVec,plane_right h12.ne,show B.col 0 1 = 0 from h₁,
      show B.col 0 2 = 0 from h₂,mul_zero,mul_zero,sub_zero]
  exact hp.trans_eq (unchanged B h01.ne (by decide : (0:Fin 3) ≠ 2) r 0).symm

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
