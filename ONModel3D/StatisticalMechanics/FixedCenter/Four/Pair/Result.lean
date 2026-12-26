module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Four

/-! A longitudinal leg in the unused weight of a marked path
ends at the field. The other path can be read as a transverse two-point
function. This gives the difference identity of anisotropy/virtual.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}
  {d e : V → (V → SpinSpace N) → ℝ}

theorem through_sum {I : Type} (s : Finset I) {F : I → (V → SpinSpace N) → ℝ}
    (hf : ∀ i, Continuous (F i)) (i j : V) (r : V → ℝ) :
    through J h (fun y => ∑ k ∈ s, F k y) i j r =
      ∑ k ∈ s, through J h (F k) i j r := by
  have he : mass J h (fun y => ∑ k ∈ s, F k y) = fun r => ∑ k ∈ s, mass J h (F k) r :=
    funext (Predict.shell_sum s hf)
  change track J i j (mass J h _) r = _
  rw [he, track_sum J i j s (fun k => Wick.continuous_mass (hf k))]
  rfl

theorem transport (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f)
    (ha : Flat a f) (hb : Flat b f) (hB : ∀ i, h i b = 0) (i j k : V) (r : V → ℝ) :
    through J h (fun y => f y * y j a) i k r =
      ∑ l, h l a * through J h (fun y => f y * y j b * y l b) i k r := by
  let F (l : V) (y : V → SpinSpace N) := f y * y j b * y l b
  have hF (l : V) : Continuous (F l) := continuous_pair hf.continuous j l b
  have hm (l : V) : Continuous (mass J h (F l)) := Wick.continuous_mass (hF l)
  have hc (l : V) : Continuous fun z => h l a * mass J h (F l) z :=
    continuous_const.mul (hm l)
  have he : mass J h (fun y => f y * y j a) = fun z => ∑ l, h l a * mass J h (F l) z := by
    funext z
    rw [one hJ hf ha]
    exact Finset.sum_congr rfl fun l _ => congrArg (h l a * ·) (two hJ hf hb hB j l z).symm
  change track J i k (mass J h _) r = _
  rw [he, track_sum J i k _ hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrFun (track_const_mul J i k (h l a) (hm l)) r

omit [DecidableEq V] in
theorem mass_sub (hf : Continuous f) (hg : Continuous g) (r : V → ℝ) :
    mass J h (fun y => f y - g y) r = mass J h f r - mass J h g r := by
  have he : (fun y => f y - g y) = fun y => f y + (-1) * g y := by
    funext y
    ring
  rw [he, mass, Predict.shell_add hf (hg.const_mul (-1)), Predict.shell_const_mul,
    neg_one_mul, ← sub_eq_add_neg]
  rfl

theorem difference (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f)
    (ha : Flat a f) (hb : Flat b f) (hB : ∀ i, h i b = 0) (i j : V) (r : V → ℝ) :
    mass J h (fun y => f y * (y i a * y j a - y i b * y j b)) r =
      ∑ k, h k a * ∑ l, h l a * through J h (fun y => f y * y j b * y l b) i k r := by
  simp only [mul_sub, ← mul_assoc]
  rw [mass_sub (continuous_pair hf.continuous i j a) (continuous_pair hf.continuous i j b),
    pair hJ hf ha, two hJ hf hb hB, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun k _ => congrArg (h k a * ·) (transport hJ hf ha hb hB i j k r)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
