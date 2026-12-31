module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Shift
import Mathlib.Tactic

/-! The global reference part of a rotation has a smaller translation cost
than its absolute fourth-moment bound. The unit step costs the square root
of the volume, by Gaussian domination for the corresponding edge test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Periodic (blockMean)
open Typical (cube cube_inj)
open Conditional (Bound)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open Cylinder.Periodic (T)
open Blocks (coefficient coefficient_pos factor factor_pos mark)

variable {N L : ℕ+} {β h : ℝ} {r k : ℕ} [NeZero r]

theorem mark_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hk : 0 < k) (hkL : k ≤ L.val) (c : Fin N) (i : T (r * L.val) L) :
    Bound (Ghost.law N β (prismMap (r * L.val) L.val) h)
      (total (prismMap (r * L.val) L.val) k (mark c) i)
      (4 * coefficient β r * k^2 * √k) := by
  have := coefficient_pos β r
  refine Bound.of_integral (Blocks.continuous_torque c _) (by positivity) ?_
  refine (Blocks.torque_bound (h := h) hβ hr hL c hk hkL i).trans_eq ?_
  have hs : (√(k:ℝ))^4 = (k:ℝ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_pow, hs]
  ring

theorem centered_step (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hk : 0 < k) (hkL : k ≤ L.val) (c : Fin N) (i : T (r * L.val) L) (d : Fin 3) :
    Bound (Ghost.law N β (prismMap (r * L.val) L.val) h)
      (jump (total (prismMap (r * L.val) L.val) k (fun j σ => (σ j).val c))
        i (step (prismMap (r * L.val) L.val) d))
      (factor β * k * √k) := by
  let p := prismMap (r * L.val) L.val
  let B := Blocks.box p i k
  let x := step p d
  let F (σ : T (r * L.val) L → Spin N) := blockMean B σ c - blockMean B (torusShift x σ) c
  have hi : Set.InjOn p (cube k : Set Site) := cube_inj (Nat.le_mul_of_pos_left _ hr) hkL
  have hcard : B.card = k^3 := Blocks.box_card hi i
  have hB : B.Nonempty := card_pos.mp (hcard.symm ▸ (by positivity : 0 < k^3))
  have hsize : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hB)
  have he : jump (total p k (fun j σ => (σ j).val c)) i x = fun σ => B.card * F σ := by
    funext σ
    rw [jump, total_shift, total]
    simp only [F, Typical.Sample.block_coord, torusShift, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hsize.ne', one_mul, add_comm x]
    rfl
  have hf : Continuous F :=
    (Blocks.continuous_average c B).sub
      ((Blocks.continuous_average c B).comp (continuous_torusShift N x))
  rw [he]
  refine ⟨continuous_const.mul hf, ?_⟩
  rw [lpNorm_fun_natCast_mul]
  have hh := Blocks.gradient hβ (hL.mul_left r) hL 0 h c d hB
  refine (mul_le_mul_of_nonneg_left hh hsize.le).trans_eq ?_
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [hcard, Nat.cast_pow, Typical.root_cube hk']
  field_simp
  rw [Real.sq_sqrt hk'.le, mul_comm]

theorem mark_step (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hk : 0 < k) (hkL : k ≤ L.val) (c : Fin N) (i : T (r * L.val) L) (d : Fin 3) :
    Bound (Ghost.law N β (prismMap (r * L.val) L.val) h)
      (jump (total (prismMap (r * L.val) L.val) k (mark c)) i
        (step (prismMap (r * L.val) L.val) d))
      (4 * (factor β * k * √k)) := by
  let p := prismMap (r * L.val) L.val
  let U (a : Fin N) (σ : T (r * L.val) L → Spin N) := torusMean σ a
  let F (a : Fin N) := jump (total p k (fun j (σ : T (r * L.val) L → Spin N) => (σ j).val a)) i (step p d)
  have hu (a : Fin N) : Continuous (U a) :=
    (EuclideanSpace.proj a).continuous.comp (continuous_torusMean N _)
  have hs (a : Fin N) (σ : T (r * L.val) L → Spin N) : |U a σ| ≤ 1 :=
    (PiLp.norm_apply_le (torusMean σ) a).trans (Typical.mean_bound σ)
  have hd (a : Fin N) := centered_step (h := h) hβ hr hL hk hkL a i d
  have he : jump (total p k (mark c)) i (step p d) =
      fun σ => 2 * (U c σ * F 0 σ - U 0 σ * F c σ) := by
    funext σ
    simp only [U, F, jump, total, mark, ← mul_sum, sum_sub_distrib, ← sum_mul]
    ring
  rw [he]
  exact couple (hu c) (hu 0) (hs c) (hs 0) (hd 0) (hd c)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
