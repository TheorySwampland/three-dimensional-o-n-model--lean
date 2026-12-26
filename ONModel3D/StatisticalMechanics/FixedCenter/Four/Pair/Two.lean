module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Leg

/-! Two legs on one axis either meet or run separately. In zero
field they must meet. This also identifies the two-color exchange with the
commutation of pinned path operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}
  {d e : V → (V → SpinSpace N) → ℝ}

def delta (i j : V) : ℝ := if i = j then 1 else 0

omit [Fintype V] in
theorem Flat.leg (ha : Flat a f) (j : V) :
    Derivative a (fun y => f y * y j a) (fun i y => delta i j * f y) := by
  have he (i : V) (y : V → SpinSpace N) :
      0 * y j a + f y * (if i = j then 1 else 0) = delta i j * f y := by
    rw [zero_mul, zero_add, mul_comm]
    rfl
  simpa only [he] using Derivative.mul ha (derive_axis j a)

theorem pair (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (ha : Flat a f)
    (i j : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i a * y j a) r =
      through J h f i j r +
        ∑ k, h k a * through J h (fun y => f y * y j a) i k r := by
  have hc : Continuous fun y => f y * y j a := hf.continuous.mul (smooth j a).continuous
  have ht (k : V) (c t : ℝ) :
      through J h (fun y => c * f y + t * (f y * y j a)) i k r =
      c * through J h f i k r + t * through J h (fun y => f y * y j a) i k r := by
    rw [through_add (hf.continuous.const_mul c) (hc.const_mul t), through_const_mul hf.continuous,
      through_const_mul hc]
  have eq : (fun y => f y * y i a * y j a) = fun y => f y * y j a * y i a :=
    funext fun _ => mul_right_comm _ _ _
  rw [eq, leg hJ (hf.mul (smooth j a)) (ha.leg j)]
  simp only [ht, Finset.sum_add_distrib]
  simp [delta, ite_mul]

theorem two (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (hb : Flat b f)
    (hB : ∀ x, h x b = 0) (i j : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i b * y j b) r = through J h f i j r := by
  rw [pair hJ hf hb]
  simp [hB]

theorem braid (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (hb : Flat b f)
    (hB : ∀ x, h x b = 0) (i j k l : V) (r : V → ℝ) :
    through J h (fun y => f y * y k b * y l b) i j r =
      through J h (fun y => f y * y i b * y j b) k l r := by
  have h2 (u v : V) : mass J h (fun y => f y * y u b * y v b) =
      track J u v (mass J h f) := funext (two hJ hf hb hB u v)
  change track J i j (mass J h _) r = track J k l (mass J h _) r
  rw [h2, h2, track_comm _ _ _ _ _ (Wick.continuous_mass hf.continuous)]

theorem three (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f) (ha : Flat a f)
    (hab : a ≠ b) (i j l : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i a * y j b * y l b) r =
      ∑ k, h k a * through J h (fun y => f y * y j b * y l b) i k r := by
  have eq : (fun y => f y * y i a * y j b * y l b) = fun y => f y * y j b * y l b * y i a :=
    funext fun _ => by ring
  rw [eq]
  exact one hJ ((hf.mul (smooth j b)).mul (smooth l b))
    ((ha.mul (flat_axis hab j)).mul (flat_axis hab l)) i r

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
