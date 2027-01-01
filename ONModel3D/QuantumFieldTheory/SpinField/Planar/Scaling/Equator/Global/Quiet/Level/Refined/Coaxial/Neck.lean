module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A point needing the single shoulder formula lies very close to one of the two chord endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace

variable {a h j r s t u v y ξ η τ ε b : ℝ} {x : Space}

def near (a j : ℝ) := triple √(1-a^2) j 0

def size (a : ℝ) (x : Space) := |gap a x| + |x 2|

def Regular (a : ℝ) (x : Space) := a^2 ≤ 10^80 * size a x

theorem coords (x : Space) : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
  rw [← real_inner_self_eq_norm_sq,Biarc.dot,Matrix.vec3_dotProduct,sq (x 0),sq (x 1),sq (x 2)]

theorem root (ha : a ∈ Ioc (0:ℝ) 1) : √(1-a^2)^2 = 1-a^2 :=
  sq_sqrt (sub_nonneg.mpr (pow_le_one₀ ha.1.le ha.2))

theorem near_unit (ha : a ∈ Ioc (0:ℝ) 1) (hj : |j| = a) : ‖near a j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,coords,near,
    triple_zero,triple_one,triple_two,root ha,← sq_abs j,hj]
  ring

theorem size_nonneg (a : ℝ) (x : Space) : 0 ≤ size a x :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem square_error (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    |(x 1)^2 - a^2| ≤ 2*size a x := by
  have hc := coords x
  rw [hx] at hc
  have hh (i : Fin 3) := (component x i).trans_eq hx
  have he : (x 1)^2-a^2 = gap a x * (√(1-a^2) + x 0) - (x 2)^2 := by
    unfold gap
    linarith only [hc,root ha]
  have hs : |√(1-a^2) + x 0| ≤ 2 := by
    have h : √(1-a^2) ≤ 1 := by
      rw [sqrt_le_iff]
      exact ⟨zero_le_one,by linarith only [sq_nonneg a]⟩
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (sqrt_nonneg _)]
    linarith only [h,hh 0]
  have hy : (x 2)^2 ≤ |x 2| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh 2)
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg (x 2)),size]
  linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg (gap a x)),hy,abs_nonneg (x 2)]

theorem one_side (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (hj : |j| = a)
    (hm : j*(x 1) ≥ 0) : a * |x 1-j| ≤ 2*size a x := by
  have hh : a ≤ |x 1+j| := by
    rw [← sq_le_sq₀ ha.1.le (abs_nonneg _),sq_abs,add_sq,← hj,sq_abs]
    linarith only [hm,sq_nonneg (x 1)]
  refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
  rw [← abs_mul,← sq_sub_sq,← sq_abs j,hj]
  exact square_error ha hx

theorem tip_distance (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (hj : |j| = a)
    (hm : j*x 1 ≥ 0) : a * ‖x-near a j‖ ≤ 4*size a x := by
  have hb := size_nonneg a x
  have h₁ : |x 0-√(1-a^2)| ≤ size a x := by
    rw [abs_sub_comm,size,gap]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : |x 2| ≤ size a x := le_add_of_nonneg_left (abs_nonneg _)
  have h₃ (b : ℝ) (h : |b| ≤ size a x) : a^2*b^2 ≤ (size a x)^2 := by
    rw [← mul_pow,← sq_abs,abs_mul,abs_of_pos ha.1]
    exact pow_le_pow_left₀ (mul_nonneg ha.1.le (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h) 2
  have h₄ := pow_le_pow_left₀ (mul_nonneg ha.1.le (abs_nonneg _)) (one_side ha hx hj hm) 2
  rw [mul_pow,sq_abs] at h₄
  rw [← sq_le_sq₀ (mul_nonneg ha.1.le (norm_nonneg _)) (by positivity),
    mul_pow,coords]
  change a^2 * ((x 0-√(1-a^2))^2 + (x 1-j)^2 + (x 2-0)^2) ≤ _
  linarith only [h₃ _ h₁,h₃ _ h₂,h₄,sq_nonneg (size a x)]

theorem sign_choice (ha : 0 < a) (x : Space) : ∃ j, |j| = a ∧ 0 ≤ j*x 1 := by
  rcases le_total 0 (x 1) with hl|hl
  · exact ⟨a,abs_of_pos ha,mul_nonneg ha.le hl⟩
  exact ⟨-a,by rw [abs_neg,abs_of_pos ha],mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr ha.le) hl⟩

theorem smaller (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (h : ¬Regular a x) :
    ∃ j : ℝ, |j| = a ∧ 0 ≤ j*x 1 ∧ ‖x-near a j‖ < a/10^30 := by
  obtain ⟨j,hj,hm⟩ := sign_choice ha.1 x
  refine ⟨j,hj,hm,lt_of_mul_lt_mul_left ?_ ha.1.le⟩
  unfold Regular at h
  linarith only [h,tip_distance ha hx hj hm,size_nonneg a x]

theorem error_bound (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) (hh : Regular a x) :
    errorSize a x ≤ 10^81 * size a x := by
  obtain ⟨j,hj,hm⟩ := sign_choice ha.1 x
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (x 1) j) ha.1.le
  rw [hj] at h₁
  have h₂ : |gap a x| ≤ size a x := le_add_of_nonneg_right (abs_nonneg _)
  unfold errorSize
  unfold Regular at hh
  linarith only [h₁,h₂,one_side ha hx hj hm,hh,size_nonneg a x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
