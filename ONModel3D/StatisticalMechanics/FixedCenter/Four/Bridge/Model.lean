module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Local

/-! A real axis with a nonnegative quadratic penalty and a free
transverse axis. Only the penalized axis requires a separate sign symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge

open Finset
open Wick (mass through)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {s w : V → ℝ}

structure Model (J : V → V → ℝ) (h : V → SpinSpace N) (f : (V → SpinSpace N) → ℝ)
    (b d : Fin N) (s : V → ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  ferro : ∀ i j, 0 ≤ J i j
  smooth : ContDiff ℝ 1 f
  nonneg : ∀ y, 0 ≤ f y
  flat : Pair.Flat b f
  blind : RealPair.Blind d f
  distinct : b ≠ d
  free : ∀ i, h i b = 0
  zero : ∀ i, h i d = 0
  slope : Pair.Derivative d f (fun i y => -s i * y i d * f y)
  penalty : ∀ i, 0 ≤ s i

theorem through_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hf : ∀ r, 0 ≤ mass J h f r)
    (i j : V) (r : V → ℝ) : 0 ≤ through J h f i j r := by
  refine Large.Wick.path_nonneg hJ (fun x a => ?_) i r
  unfold Stiffness.Mark.pin
  split
  · exact hf _
  · exact le_rfl

theorem coefficient_nonneg (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
    (i j k l : V) (r : V → ℝ) :
    0 ≤ through J h (fun y => f y * y j b * y l b) i k r := by
  refine through_nonneg hJ₀ (fun x => ?_) _ _ _
  rw [Pair.two hJ hf hb hB]
  exact Wick.through_nonneg hJ₀ hf₀ j l x

theorem coefficient_le (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
    (i j k l : V) :
    through J h (fun y => f y * y k b * y l b) i j 1 ≤
      mass J h (fun y => f y * y i b * y j b) 1 := by
  rw [Pair.two hJ hf hb hB]
  refine Wick.through_mono hJ₀ (Pair.continuous_pair hf.continuous k l b)
    hf.continuous ?_ _ _
  intro y hy
  have h1 (u : V) : |y u b| ≤ 1 := by
    refine le_trans ?_ ((norm_le_pi_norm y u).trans hy)
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)
  have hm : y k b * y l b ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1 k)).trans (h1 l)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (hf₀ _) hm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end
