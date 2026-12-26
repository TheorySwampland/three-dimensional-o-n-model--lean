module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Second

/-! The first two derivatives under quadratic perturbation of a bounded test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Function
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : (E → ℝ) → ℝ} {f D R : E → ℝ}

def tilt (f D R : E → ℝ) (t : ℝ) (y : E) :=
  f y * Real.exp (t * D y - t ^ 2 / 2 * R y)

def tiltSlope (f D R : E → ℝ) (t : ℝ) (y : E) :=
  tilt f D R t y * (D y - t * R y)

def tiltSecond (f D R : E → ℝ) (t : ℝ) (y : E) :=
  tilt f D R t y * ((D y - t * R y) ^ 2 - R y)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] in
theorem tilt_deriv (t : ℝ) (y : E) :
    HasDerivAt (fun t => tilt f D R t y) (tiltSlope f D R t y) t := by
  have hd := hasDerivAt_id' t
  have h := (((hd.mul_const (D y)).sub (((hd.pow 2).div_const 2).mul_const (R y))).exp).const_mul (f y)
  apply h.congr_deriv
  unfold tiltSlope tilt
  simp only [Pi.sub_apply,Pi.pow_apply]
  push_cast
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] in
theorem tilt_second (t : ℝ) (y : E) :
    HasDerivAt (fun t => tiltSlope f D R t y) (tiltSecond f D R t y) t := by
  apply ((tilt_deriv (f := f) (D := D) (R := R) t y).fun_mul (((hasDerivAt_id' t).mul_const (R y)).const_sub (D y))).congr_deriv
  unfold tiltSecond tiltSlope
  ring

variable (hf : Continuous f) (hD : Continuous D) (hR : Continuous R)
include hf hD hR

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cont_tilt : Continuous (uncurry (tilt f D R)) := by
  unfold uncurry tilt
  fun_prop

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cont_slope : Continuous (uncurry (tiltSlope f D R)) := by
  unfold uncurry tiltSlope tilt
  fun_prop

theorem averaged_slope (p : Lens L) (t : ℝ) :
    HasDerivAt (fun s => L (tilt f D R s)) (L (tiltSlope f D R t)) t :=
  p.deriv (cont_tilt hf hD hR) (cont_slope hf hD hR) tilt_deriv t

theorem averaged_second (p : Lens L) :
    HasDerivAt (fun s => L (tiltSlope f D R s))
      (L (fun y => f y * (D y ^ 2 - R y))) 0 := by
  have h : Continuous (uncurry (tiltSecond f D R)) := by
    unfold uncurry tiltSecond tilt
    fun_prop
  have he : tiltSecond f D R 0 = fun y => f y * (D y ^ 2 - R y) := by
    ext y
    simp [tiltSecond,tilt]
  rw [← he]
  exact p.deriv (cont_slope hf hD hR) h tilt_second 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
