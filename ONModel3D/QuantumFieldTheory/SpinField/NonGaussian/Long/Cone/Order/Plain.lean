module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Form

/-! The one mark form at fixed radii is nonpositive on signed legs which miss the marked site. The comparison at a negative mark with a small source keeps only the leading terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Prediction Bridge.Chain.Projection
open StatisticalMechanics.PhaseDiagram
open scoped Topology ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q v d : I → ℝ} {x : I}

/-- For arbitrary real legs v and nonnegative legs d. -/
theorem plain (hq : 0 ≤ q) (hd : 0 ≤ d) (v : I → ℝ) (x : I) :
    near g q x d * cross g q x v v ≤ 2 * near g q x v * cross g q x d v := by
  let w (z : I → Circle) := -Complex.I * legs q v z
  let c (z : I → Circle) := -Complex.I * conj (Clone.amplitude q z x)
  let e (z : I → Circle) := -Complex.I * legs q d z
  have cw : Continuous w := continuous_const.mul (continuous_legs q v)
  have ce : Continuous e := continuous_const.mul (continuous_legs q d)
  have cc : Continuous c := continuous_const.mul
    (Complex.continuous_conj.comp (continuous_amplitude q x))
  let E (t : ℝ) (z : I → Circle) := Complex.exp ((t:ℂ) * w z)
  have cE (t : ℝ) : Continuous (E t) := Complex.continuous_exp.comp (continuous_const.mul cw)
  let b (j : I) : I → ℝ := Pi.single j 1
  have hs (h : I → ℝ) (z) : LeeYang.Tilt.source b q h 0 z = legs q h z := by
    simp only [LeeYang.Tilt.source,b,LeeYang.Tilt.planar_single,Pi.zero_apply,Complex.ofReal_zero,
      zero_mul,add_zero]
    rfl
  have hE (t : ℝ) (z) : Complex.exp (-Complex.I * LeeYang.Tilt.source b q (t • v) 0 z) = E t z := by
    rw [hs]
    refine congrArg Complex.exp ?_
    simp only [w,legs,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum]
    ring
  have hval (t : ℝ) (k : ℕ) : LeeYang.Tilt.value g q 0 x b (t • v) 0 k =
      average g q fun z => c z ^ k * E t z := by
    simp only [LeeYang.Tilt.value,average,hE,Pi.zero_apply,Complex.ofReal_zero,zero_mul,
      Finset.sum_const_zero,Complex.exp_zero,one_mul]
    rfl
  have hslo (t : ℝ) (k : ℕ) : LeeYang.Tilt.slope g q 0 x b (t • v) 0 d 0 k =
      average g q fun z => e z * c z ^ k * E t z := by
    simp only [LeeYang.Tilt.slope,hE]
    simp only [average,hs,Pi.zero_apply,Complex.ofReal_zero,zero_mul,
      Finset.sum_const_zero,Complex.exp_zero,one_mul]
    rfl
  have h₁ := first g (q := q) cc cw
  have h₂ := first g (q := q) (Φ := fun z => e z * c z^2) (ce.mul (cc.pow 2)) cw
  have h₃ := initial g (q := q) (Φ := fun z => e z * c z^1) (ce.mul (cc.pow 1)) cw
  have h₄ := second g (q := q) (Φ := fun z => c z^2) (cc.pow 2) cw
  have l₁ : (average g q fun z => c z * w z) = -near g q x v := by
    have h : (fun z => c z * w z) = fun z => ((-1:ℝ):ℂ) * (conj (Clone.amplitude q z x) * legs q v z) := by
      funext z
      simp only [c,w,Complex.ofReal_neg,Complex.ofReal_one]
      linear_combination (conj (Clone.amplitude q z x) * legs q v z) * Complex.I_sq
    rw [h,average_real,average_one,neg_one_mul]
  have l₂ : (average g q fun z => e z * c z^2 * w z) = 2 * cross g q x d v := by
    rw [← average_two g hq]
    refine congrArg (average g q) (funext fun z => ?_)
    simp only [e,c,w]
    linear_combination (conj (Clone.amplitude q z x)^2 * (legs q d z * legs q v z)) *
      (Complex.I^2 - 1) * Complex.I_sq
  have l₃ : (average g q fun z => e z * c z^1) = -near g q x d := by
    have h : (fun z => e z * c z^1) = fun z => ((-1:ℝ):ℂ) * (conj (Clone.amplitude q z x) * legs q d z) := by
      funext z
      simp only [c,e,pow_one,Complex.ofReal_neg,Complex.ofReal_one]
      linear_combination (conj (Clone.amplitude q z x) * legs q d z) * Complex.I_sq
    rw [h,average_real,average_one,neg_one_mul]
  have l₄ : (average g q fun z => c z^2 * (w z^2/2)) = cross g q x v v := by
    have h : (fun z => c z^2 * (w z^2/2)) = fun z => ((1/2:ℝ):ℂ) *
        (conj (Clone.amplitude q z x)^2 * (legs q v z * legs q v z)) := by
      funext z
      simp only [c,w]
      push_cast
      linear_combination (conj (Clone.amplitude q z x)^2 * (legs q v z * legs q v z)) / 2 *
        (Complex.I^2 - 1) * Complex.I_sq
    rw [h,average_real,average_two g hq]
    ring
  rw [l₁] at h₁
  rw [l₂] at h₂
  rw [l₃] at h₃
  rw [l₄] at h₄
  have z₁ : average g q (fun z => c z) = 0 := by
    simpa only [pow_one] using average_free g (-Complex.I) q x one_ne_zero
  have z₂ : average g q (fun z => e z * c z^2) = 0 := by
    rw [← average_odd g (Complex.I) q d x]
    refine congrArg (average g q) (funext fun z => ?_)
    simp only [e,c]
    linear_combination (-Complex.I * conj (Clone.amplitude q z x)^2 * legs q d z) * Complex.I_sq
  have z₃ : average g q (fun z => c z^2) = 0 := by
    rw [← average_free g (-1) q x two_ne_zero]
    refine congrArg (average g q) (funext fun z => ?_)
    simp only [c]
    linear_combination (conj (Clone.amplitude q z x)^2) * Complex.I_sq
  have z₄ : average g q (fun z => c z^2 * w z) = 0 := by
    rw [← average_odd g (Complex.I) q v x]
    refine congrArg (average g q) (funext fun z => ?_)
    simp only [w,c]
    linear_combination (-Complex.I * conj (Clone.amplitude q z x)^2 * legs q v z) * Complex.I_sq
  have hk := le_of_tendsto_of_tendsto (h₁.mul h₂) (h₃.mul h₄) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : (0:ℝ) < t := ht
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
    have hcmp := LeeYang.Tilt.compare g q (ψ := 0) le_rfl x (b := b)
      (fun j => Pi.single_nonneg.mpr zero_le_one) (t • v) 0 hd (le_refl (0 : I → ℝ)) 1
    rw [hval,hval,hslo,hslo] at hcmp
    have e₁ : average g q (fun z => c z^1 * E t z) =
        t * average g q (fun z => c z * ((E t z - 1)/t)) := by
      rw [← average_real]
      have ha := average_add g (q := q) (Φ := fun z => (t:ℂ) * (c z * ((E t z - 1)/t))) (Ψ := c)
        (continuous_const.mul (cc.mul (((cE t).sub continuous_const).div_const _))) cc
      rw [z₁,add_zero] at ha
      rw [← ha]
      refine congrArg (average g q) (funext fun z => ?_)
      field_simp
      ring
    have e₂ : average g q (fun z => e z * c z^(1+1) * E t z) =
        t * average g q (fun z => e z * c z^2 * ((E t z - 1)/t)) := by
      rw [← average_real]
      have ha := average_add g (q := q) (Φ := fun z => (t:ℂ) * (e z * c z^2 * ((E t z - 1)/t)))
        (Ψ := fun z => e z * c z^2)
        (continuous_const.mul ((ce.mul (cc.pow 2)).mul (((cE t).sub continuous_const).div_const _)))
        (ce.mul (cc.pow 2))
      rw [z₂,add_zero] at ha
      rw [← ha]
      refine congrArg (average g q) (funext fun z => ?_)
      field_simp
      ring
    have e₄ : average g q (fun z => c z^(1+1) * E t z) =
        t^2 * average g q (fun z => c z^2 * ((E t z - 1 - (t:ℂ)*w z)/t^2)) := by
      have ha := average_add g (q := q)
        (Φ := fun z => ((t^2:ℝ):ℂ) * (c z^2 * ((E t z - 1 - (t:ℂ)*w z)/t^2)))
        (Ψ := fun z => c z^2 + (t:ℂ) * (c z^2 * w z))
        (continuous_const.mul ((cc.pow 2).mul ((((cE t).sub continuous_const).sub
          (continuous_const.mul cw)).div_const _)))
        ((cc.pow 2).add (continuous_const.mul ((cc.pow 2).mul cw)))
      have hb := average_add g (q := q) (Φ := fun z => c z^2) (Ψ := fun z => (t:ℂ) * (c z^2 * w z))
        (cc.pow 2) (continuous_const.mul ((cc.pow 2).mul cw))
      rw [average_real g t fun z => c z^2 * w z,z₃,z₄,mul_zero,add_zero] at hb
      rw [hb,add_zero,average_real] at ha
      rw [← ha]
      refine congrArg (average g q) (funext fun z => ?_)
      push_cast
      field_simp
      ring
    rw [e₁,e₂,e₄] at hcmp
    refine le_of_mul_le_mul_left ?_ (pow_pos ht₀ 2)
    linarith only [hcmp])
  linarith only [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
