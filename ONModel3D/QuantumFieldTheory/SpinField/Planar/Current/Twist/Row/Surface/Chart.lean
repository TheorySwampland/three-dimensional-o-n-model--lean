module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Variation

/-! A rounded cubical height with six global continuations. On a
face, continue just the active coordinate affinely. Its derivative
keeps absolute value one everywhere, even inside the central box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian.Height.Wave

abbrev Face := Fin 3 × Bool

def side (b : Face) : ℝ := if b.2 then 1 else -1

theorem abs_side (b : Face) : |side b| = 1 := by unfold side; split <;> simp

def base (s : ℝ) (x : Space) := s/2 - ∑ j, ridge s (x j)

def axis (s : ℝ) (b : Face) (j : Fin 3) (x : ℝ) :=
  if j = b.1 then ramp (s/20) (s/20) + ((side b*x-s)-s/20) else ridge s x

def rate (s : ℝ) (b : Face) (j : Fin 3) (x : ℝ) :=
  if j = b.1 then side b else tilt s x

def chart (s : ℝ) (b : Face) (x : Space) := s/2 - ∑ j, axis s b j (x j)

variable {s δ : ℝ} {N : ℕ} {b : Face} {x y : Space}

theorem chart_eq (hs : 0 < s) (hx : s+s/20 ≤ side b * x b.1) :
    chart s b x = base s x := by
  refine congrArg (s/2 - ·) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hj : j = b.1
  · subst j
    rw [axis,ite_eq_left rfl,← ridge_affine hs hx]
    unfold side
    split
    · rw [one_mul]
    · rw [neg_one_mul,ridge_even]
  rw [axis,ite_eq_right hj]

theorem axis_derivative (s : ℝ) (b : Face) (j : Fin 3) (x : ℝ) :
    HasDerivAt (axis s b j) (rate s b j x) x := by
  unfold axis rate
  by_cases hj : j = b.1
  · have h := ((((hasDerivAt_id' x).const_mul (side b)).sub_const s).sub_const (s/20)).const_add
      (ramp (s/20) (s/20))
    simpa only [ite_eq_left hj,mul_one] using! h
  simpa only [ite_eq_right hj] using! ridge_derivative s x

theorem rate_lip (hs : 0 < s) (b : Face) (j : Fin 3) (x y : ℝ) :
    |rate s b j x - rate s b j y| ≤ 40 * |x-y| / s := by
  unfold rate
  split
  · rw [sub_self,abs_zero]
    positivity
  exact tilt_lip hs x y

def linear (s : ℝ) (b : Face) (x : Space) : Space →L[ℝ] ℝ :=
  -(∑ j, rate s b j (x j) • EuclideanSpace.proj j)

theorem derivative (s : ℝ) (b : Face) (x : Space) :
    HasFDerivAt (chart s b) (linear s b x) x := by
  unfold chart linear
  apply HasFDerivAt.const_sub
  apply HasFDerivAt.fun_sum
  intro j _
  exact (axis_derivative s b j (x j)).comp_hasFDerivAt (f := fun y : Space => y j) x
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j)

theorem linear_apply (s : ℝ) (b : Face) (x z : Space) :
    linear s b x z = -(∑ j, rate s b j (x j) * z j) := by
  rw [linear,neg_apply,sum_apply]
  rfl

theorem norm_linear (s : ℝ) (b : Face) (x : Space) : 1 ≤ ‖linear s b x‖ := by
  let z : Space := EuclideanSpace.single b.1 1
  have hm : ‖linear s b x z‖ = 1 := by
    rw [linear_apply,Real.norm_eq_abs,abs_neg,Finset.sum_eq_single b.1]
    · simp [rate,z,abs_side]
    · intro j _ hj
      simp [z,hj]
    · simp
  have h := (linear s b x).le_opNorm z
  rwa [hm,show ‖z‖ = 1 by simp [z],mul_one] at h

theorem linear_lip (hs : 0 < s) (b : Face) (x y : Space) :
    ‖linear s b x - linear s b y‖ ≤ 120 * ‖x-y‖ / s := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  rw [sub_apply,linear_apply,linear_apply,Real.norm_eq_abs,
    neg_sub_neg,abs_sub_comm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (Finset.sum_le_sum (g := fun _ => (40 * ‖x-y‖ / s) * ‖z‖) ?_) ?_)
  · intro j _
    rw [← sub_mul,abs_mul]
    exact mul_le_mul ((rate_lip hs b j _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_coord_le (x-y) j) (by norm_num)) hs.le))
      (abs_coord_le z j) (abs_nonneg _) (by positivity)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem chart_variation (hs : 0 < s) (hδ : 0 ≤ δ)
    (hN : 3 * (2:ℝ)^N ≤ δ*s) (b : Face) :
    Variation (chart s b) N (48*δ) := by
  refine ⟨fun x => (derivative _ _ x).differentiableAt,fun x => ?_,fun x y _ => ?_⟩
  · rw [(derivative _ _ x).fderiv]
    exact zero_lt_one.trans_le (norm_linear _ _ _)
  rw [(derivative _ _ x).fderiv,(derivative _ _ y).fderiv]
  refine (mul_le_mul_of_nonneg_right (linear_lip hs b x y) (by positivity)).trans
    (le_trans ?_ (le_mul_of_one_le_right (by positivity) (norm_linear s b y)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hN (norm_nonneg (x-y)),
    mul_nonneg (show 0 ≤ δ*s by positivity) (norm_nonneg (x-y))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
