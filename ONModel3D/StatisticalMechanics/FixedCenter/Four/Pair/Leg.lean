module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Track

/-! The single marked leg is a sum over all possible stopping
sites. Its source includes both the derivative of the weight and the
external field at the stopping site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}
  {d e : V → (V → SpinSpace N) → ℝ}

open PhaseDiagram.Decay.Far.Cut (slope continuous_slope hasFDerivAt_slope)
open Large.Wick (path sweep path_unique)
open Predict (shell shell_leg shell_add shell_sum shell_const_mul inner_force force)

theorem path_eq_sum {F : V → (V → ℝ) → ℝ} (hc : ∀ x, Continuous (F x)) (i : V) (r : V → ℝ) :
    path J F i r = ∑ j, track J i j (F j) r := by
  have he : F = fun x z => ∑ j, Mark.pin (F j) j x z := by
    funext x z
    simp [Mark.pin]
  conv_lhs => rw [he]
  exact Mark.path_sum _ (fun j => Mark.continuous_pin (hc j) j) _ _

private theorem leg_step (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f)
    (hd : Derivative a f d) (i : V) :
    mass J h (fun y => f y * y i a) = sweep i fun r =>
      mass J h (fun y => d i y + h i a * f y) r +
        ∑ x, J i x * mass J h (fun y => f y * y x a) r := by
  let v : SpinSpace N := EuclideanSpace.single a 1
  have hl := shell_leg (h := h) hJ (continuous_slope hf i) i hf.continuous
    (hasFDerivAt_slope hf i) v
  have he (y : V → SpinSpace N) :
      slope f i y v + f y * ⟪v, force J h y i⟫_ℝ =
      (d i y + h i a * f y) + ∑ x, J i x * (f y * y x a) := by
    rw [inner_force]
    simp only [v, hd.slope_eq hf, EuclideanSpace.inner_single_left, map_one, one_mul,
      mul_add, Finset.mul_sum]
    rw [add_assoc, mul_comm (f y) (h i a)]
    exact congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring))
  have hp (y : V → SpinSpace N) : ⟪v, y i⟫_ℝ * f y = f y * y i a := by
    simp [v, EuclideanSpace.inner_single_left, mul_comm]
  simp only [he, hp] at hl
  refine hl.trans (congrArg (sweep i) (funext fun r => ?_))
  have hc (x : V) : Continuous fun y => J i x * (f y * y x a) :=
    continuous_const.mul (hf.continuous.mul (smooth x a).continuous)
  have hg : Continuous fun y => d i y + h i a * f y :=
    (hd.continuous hf i).add (continuous_const.mul hf.continuous)
  rw [shell_add hg (continuous_finsetSum _ fun x _ => hc x), shell_sum _ hc]
  simp only [shell_const_mul, mass]

theorem leg (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (hd : Derivative a f d)
    (i : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i a) r =
      ∑ k, through J h (fun y => d k y + h k a * f y) i k r := by
  have hc (k : V) : Continuous (mass J h fun y => d k y + h k a * f y) :=
    Wick.continuous_mass ((hd.continuous hf k).add (continuous_const.mul hf.continuous))
  have he := path_unique hc (fun i => Wick.continuous_mass (J := J) (h := h)
    (hf.continuous.mul (smooth i a).continuous)) (leg_step hJ hf hd) i
  exact (congrFun he r).trans (path_eq_sum hc i r)

theorem through_const_mul (hf : Continuous f) (c : ℝ) (i j : V) (r : V → ℝ) :
    through J h (fun y => c * f y) i j r = c * through J h f i j r := by
  have h1 : mass J h (fun y => c * f y) = fun r => c * mass J h f r :=
    funext (shell_const_mul c f)
  change track J i j (mass J h _) r = _
  rw [h1, track_const_mul J i j c (Wick.continuous_mass hf)]
  rfl

theorem through_add (hf : Continuous f) (hg : Continuous g) (i j : V) (r : V → ℝ) :
    through J h (fun y => f y + g y) i j r = through J h f i j r + through J h g i j r := by
  have h1 : mass J h (fun y => f y + g y) = fun r => mass J h f r + mass J h g r :=
    funext (shell_add hf hg)
  change track J i j (mass J h _) r = _
  rw [h1, track_add J i j (Wick.continuous_mass hf) (Wick.continuous_mass hg)]
  rfl

theorem one (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (ha : Flat a f)
    (i : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i a) r = ∑ k, h k a * through J h f i k r := by
  rw [leg hJ hf ha]
  simp only [zero_add, through_const_mul hf.continuous]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
