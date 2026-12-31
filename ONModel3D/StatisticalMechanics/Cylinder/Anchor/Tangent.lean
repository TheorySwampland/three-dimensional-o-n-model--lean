module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Series
public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Exchange
import Mathlib.Tactic

/-! Compare diagonal conductance with the two-colour quadratic
harmonic by a tangent inequality before summing over the number of
open chains. The tilt parameter is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

def diagonal (J : V → V → ℝ) (h : ℝ) (s : Finset V) (x : V → ℝ) :=
  ∑ i ∈ s, Sign.M J (fun _ => h) x i i

theorem continuous_diagonal (s : Finset V) : Continuous (diagonal J h s) :=
  continuous_finsetSum _ fun i _ => Sign.continuous_M i i

def tilt (J : V → V → ℝ) (s : Finset V) (t : ℝ) (x : V → ℝ) :=
  Real.exp (2*t*square s x) * Wick.partition J x

theorem smooth_tilt (s : Finset V) (t : ℝ) : ContDiff ℝ 1 (tilt J s t) :=
  (contDiff_const.mul (smooth_square _)).exp.mul smooth_partition

theorem tangent (a b z d t : ℝ) :
    2 * Real.exp (t*(a+b-d)) * (1+t*(d-a)+t*z) ≤ Real.exp (2*t*z) + Real.exp (2*t*b) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(d-a+z)))
    (Real.exp_pos (t*(a+b-d))).le
  rw [← Real.exp_add,show t*(a+b-d)+t*(d-a+z) = t*z+t*b by ring,Real.exp_add] at h
  have h₁ := sq_nonneg (Real.exp (t*z) - Real.exp (t*b))
  rw [show 2*t*z=2*(t*z) by ring,show 2*t*b=2*(t*b) by ring,
    two_mul (t*z),two_mul (t*b),Real.exp_add,Real.exp_add]
  linarith only [h,h₁]

theorem linear_compare (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j)
    (s : Finset V) (h t d b : ℝ) (k : ℕ) (x : V → ℝ) :
    let w := chain J h k (Wick.partition J)
    let a := 2 * Real.exp (t*(square s x+b-d))
    a * (1+t*(d-square s x)) * w x + a * t * trace J s w x ≤
      chain J h k (tilt J s t) x + Real.exp (2*t*b) * w x := by
  let u := 2 * Real.exp (t*(square s x+b-d))
  let v := u * (1+t*(d-square s x))
  let W := Wick.partition J
  let T := trace J s W
  have hW : Continuous W := Wick.continuous_partition
  have hT : Continuous T := continuous_trace s hW
  have hq (y : V → ℝ) : v * W y + u * t * T y ≤ tilt J s t y + Real.exp (2*t*b) * W y := by
    have h₁ := mul_le_mul_of_nonneg_right (tangent (square s x) b (square s y) d t)
      (Wick.partition_pos (J := J) y).le
    unfold T W tilt v u
    rw [trace_partition hs]
    linarith only [h₁]
  have hc := chain_mono (h := h) hJ k
    (f := fun y => v * W y + u * t * T y)
    (g := fun y => tilt J s t y + Real.exp (2*t*b) * W y)
    ((continuous_const.mul hW).add (continuous_const.mul hT))
    ((smooth_tilt _ _).continuous.add (continuous_const.mul hW)) hq x
  rw [chain_add (f := fun y => v * W y) (g := fun y => u*t * T y) J h k
    (continuous_const.mul hW) (continuous_const.mul hT),chain_mul J h k _ hW,chain_mul J h k _ hT,
    chain_add (g := fun y => Real.exp (2*t*b) * W y) J h k (smooth_tilt _ _).continuous
      (continuous_const.mul hW),chain_mul J h k _ hW] at hc
  unfold T at hc
  rw [← trace_chain J h s k hW] at hc
  exact hc

def common (J : V → V → ℝ) (h : ℝ) (s : Finset V) (t : ℝ) (x y : V → ℝ) (r : ℝ) :=
  2 * Real.exp (t*(square s x + square s y - diagonal J h s x)) * (Wick.partition J y * r)

theorem point (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j)
    (s : Finset V) (h t : ℝ) (k : ℕ) (x y : V → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let w := chain J h k (Wick.partition J)
    let u := common J h s t x y r
    w x * (u * (1 + t*(diagonal J h s x - square s x))) + trace J s w x * (u*t) ≤
      chain J h k (tilt J s t) x * (Wick.partition J y * r) + w x * (tilt J s t y * r) := by
  have hh := mul_le_mul_of_nonneg_right (linear_compare hs hJ s h t
    (diagonal J h s x) (square s y) k x) (mul_nonneg (Wick.partition_pos (J := J) y).le hr)
  dsimp only [common,tilt]
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
