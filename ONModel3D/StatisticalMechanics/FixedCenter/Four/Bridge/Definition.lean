module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Result

/-! The two-path auxiliary matrix of anisotropy/virtual.md,
without division by the partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge

open Finset
open Wick (mass through)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {s w : V → ℝ}

def M (J : V → V → ℝ) (h : V → SpinSpace N) (f : (V → SpinSpace N) → ℝ)
    (b : Fin N) (w : V → ℝ) (i j : V) : ℝ :=
  ∑ k, w k * ∑ l, w l * through J h (fun y => f y * y j b * y l b) i k 1

theorem M_field (hJ : ∀ i j, J i j = J j i) (hf : ContDiff ℝ 1 f)
    (ha : Pair.Flat a f) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0) (i j : V) :
    M J h f b (fun k => h k a) i j =
      mass J h (fun y => f y * (y i a * y j a - y i b * y j b)) 1 :=
  (Pair.difference hJ hf ha hb hB i j 1).symm

theorem M_symm (hJ : ∀ i j, J i j = J j i) (hf : ContDiff ℝ 1 f)
    (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0) (w : V → ℝ) (i j : V) :
    M J h f b w i j = M J h f b w j i := by
  simp only [M, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [Pair.braid hJ hf hb hB i k j l, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end
