module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Scale
import Mathlib.Tactic

/-! The rotation source on a box of side k costs at most a constant times
k² √(min k n). Large boxes use cancellation over the averaging offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory
open Typical (cube cube_inj cube_nonempty)
open Conditional (Bound)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open Cylinder.Periodic (T)
open Blocks (coefficient factor mark)

variable {N L : ℕ+} {β h : ℝ} {r k n : ℕ} [NeZero r]

theorem small (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) (hk : 0 < k) (hkn : k ≤ n)
    (u : Site) (c : Fin N) (i : T (r * L.val) L) :
    let p := prismMap (r * L.val) L.val
    Bound (Ghost.law N β p h) (total p k (arrow p n u c) i) (scale β r * k^2 * √k) := by
  intro p
  have hkL := hkn.trans hnL
  have hi : Set.InjOn p (cube k : Set Site) := cube_inj (Nat.le_mul_of_pos_left _ hr) hkL
  have he := sum_bound (Blocks.box p i k) (error p n u c)
    (fun j _ => error_bound (h := h) hβ hr hL hn hnL u c j)
  rw [Blocks.box_card hi, Nat.cast_pow] at he
  have hm := mark_bound (h := h) hβ hr hL hk hkL c i
  have ht : total p k (arrow p n u c) i = fun σ =>
      total p k (mark c) i σ + ∑ j ∈ Blocks.box p i k, error p n u c j σ := by
    funext σ
    simp only [total, error, sum_sub_distrib, add_sub_cancel]
  rw [ht]
  exact (hm.add he).mono (small_price (Nat.cast_nonneg k)
    (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hkn) β r)

theorem large (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnk : n ≤ k) (hkL : k ≤ L.val)
    {u : Site} (hu : u ∈ cube n) (c : Fin N) (i : T (r * L.val) L) :
    let p := prismMap (r * L.val) L.val
    Bound (Ghost.law N β p h) (jump (total p k (arrow p n u c)) i (p u))
      (scale β r * k^2 * √n) := by
  intro p
  have hk := hn.trans_le hnk
  have hi : Set.InjOn p (cube k : Set Site) := cube_inj (Nat.le_mul_of_pos_left _ hr) hkL
  have hj (j : T (r * L.val) L) (d : Fin 3) :
      Bound (Ghost.law N β p h) (jump (total p k (arrow p n u c)) j (step p d))
        (4 * (factor β * k * √k) + k^2 * (2 * (4 * (coefficient β r / √n)))) := by
    have hm := mark_step (h := h) hβ hr hL hk hkL c j d
    have he := surface hi (error_bound (h := h) hβ hr hL hn (hnk.trans hkL) u c) j d
    have ht : jump (total p k (arrow p n u c)) j (step p d) = fun σ =>
        jump (total p k (mark c)) j (step p d) σ +
        jump (total p k (error p n u c)) j (step p d) σ := by
      funext σ
      simp only [jump, total, error, sum_sub_distrib]
      ring
    rw [ht]
    exact hm.add he
  exact (jump_cube hj i hu).mono (large_price (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnk) β r)

theorem average_bound {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hn : 0 < n) (F : Site → Ω → ℝ) (hF : ∀ u ∈ cube n, Bound μ (F u) K) :
    Bound μ (fun σ => (∑ u ∈ cube n, F u σ) / (cube n).card) K :=
  ⟨(continuous_finsetSum _ fun u hu => (hF u hu).continuous).div_const _,
    Blocks.fourth_average (cube_nonempty hn) F (fun u hu => (hF u hu).continuous)
      (fun u hu => (hF u hu).norm)⟩

theorem estimate (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) (hk : 0 < k) (hkL : k ≤ L.val)
    (c : Fin N) (i : T (r * L.val) L) :
    let p := prismMap (r * L.val) L.val
    Bound (Ghost.law N β p h) (Parts.torque (matrix p n) 0 c (Blocks.box p i k))
      (scale β r * k^2 * √(min k n : ℕ)) := by
  intro p
  rcases le_total k n with hkn | hnk
  · rw [min_eq_left hkn, torque_eq]
    exact average_bound hn (fun u => total p k (arrow p n u c) i) fun u _ =>
      small hβ hr hL hn hnL hk hkn u c i
  · rw [min_eq_right hnk, torque_shift]
    have hh := average_bound hn (fun u => jump (total p k (arrow p n u c)) i (p u))
      (fun _ hu => large (h := h) hβ hr hL hn hnk hkL hu c i)
    simp only [jump, total_shift] at hh
    exact hh

theorem torque_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) (hk : 0 < k) (hkL : k ≤ L.val)
    (c : Fin N) (i : T (r * L.val) L) :
    let p := prismMap (r * L.val) L.val
    (∫ σ, Parts.torque (matrix p n) 0 c (Blocks.box p i k) σ ^ 4 ∂Ghost.law N β p h) ≤
      scale β r ^ 4 * k^8 * n^2 := by
  intro p
  have hs := scale_pos β r
  have ha := estimate (h := h) hβ hr hL hn hnL hk hkL c i
  have hl := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr (min_le_right k n))
  refine (ha.mono (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ scale β r * k^2))).integral.trans_eq ?_
  have hn' : (√(n:ℝ))^4 = (n:ℝ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_pow, hn']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
