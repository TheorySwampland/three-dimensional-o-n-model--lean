module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix.Signed
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A three-point bound for two transverse legs through a common
vertex. A signed test removes the diagonal terms, and also treats
zero kernels without imposing connectivity on the graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix

open StatisticalMechanics FixedCenter Four

section Algebra

variable {V : Type} {K : V → ℝ} {B : V → V → ℝ} {m : ℝ}

private theorem cross (hm : 0 < m) (hB : ∀ x y, 0 ≤ B x y)
    (hs : ∀ x y, B x y = B y x)
    (hq : ∀ (p : Fin 3 → V) (d : Fin 3 → ℝ),
      m * (∑ a, ∑ c, d a * d c * B (p a) (p c)) ≤ (∑ a, d a * K (p a)) ^ 2)
    (x y z : V) (a b c : ℝ) :
    2*m*(a*b*B x y + a*c*B x z + c*b*B z y) ≤ (a*K x + b*K y + c*K z)^2 := by
  have h := hq ![x,y,z] ![a,b,c]
  simp [Fin.sum_univ_three] at h
  rw [hs y x,hs z x,hs y z] at h
  have hd := mul_nonneg hm.le (add_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg a) (hB x x)) (mul_nonneg (sq_nonneg b) (hB y y)))
    (mul_nonneg (sq_nonneg c) (hB z z)))
  linarith only [hd,h]

private theorem vanish {u D : ℝ} (hm : 0 < m) (hu : 0 ≤ u)
    (h : ∀ a : ℝ, 2*m*(a*u) ≤ D) : u = 0 := by
  apply le_antisymm _ hu
  by_contra! hp
  have ht := h ((D+1)/(2*m*u))
  have he : 2*m*(((D+1)/(2*m*u))*u) = D+1 := by field_simp
  linarith only [ht,he]

theorem of_signed (hm : 0 < m) (hK : ∀ x, 0 ≤ K x) (hB : ∀ x y, 0 ≤ B x y)
    (hs : ∀ x y, B x y = B y x)
    (hq : ∀ (p : Fin 3 → V) (d : Fin 3 → ℝ),
      m * (∑ a, ∑ c, d a * d c * B (p a) (p c)) ≤ (∑ a, d a * K (p a)) ^ 2)
    (x y z : V) :
    K z * B x y ≤ 2 * (K y * B x z + K x * B z y) := by
  have h := cross hm hB hs hq x y z
  have h₀ : 0 ≤ 2 * (K y * B x z + K x * B z y) := mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (hK y) (hB x z)) (mul_nonneg (hK x) (hB z y)))
  rcases (hK z).eq_or_lt with hz|hz
  · rwa [← hz,zero_mul]
  rcases (hK x).eq_or_lt with hx|hx
  · have he := vanish (D := K y ^ 2) hm (hB x y) fun a => by simpa [← hx] using h a 1 0
    rw [he,mul_zero]
    exact h₀
  rcases (hK y).eq_or_lt with hy|hy
  · have he := vanish (D := K x ^ 2) hm (hB x y) fun a => by simpa [← hy] using h 1 a 0
    rw [he,mul_zero]
    exact h₀
  have ht := h (K y*K z) (K x*K z) (-2*K x*K y)
  rw [show K y*K z*K x + K x*K z*K y + -2*K x*K y*K z = 0 by ring,
    zero_pow two_ne_zero] at ht
  rw [← mul_zero (2*m)] at ht
  have hh := le_of_mul_le_mul_left ht (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < K x * K y * K z by positivity)
  linarith only [hh]

end Algebra

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
    {J : V → V → ℝ} {h : V → SpinSpace N} {b : Fin N}

theorem triangle (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hz : ∀ i, h i b = 0) (i x y z : V) :
    let K := fun x => Wick.through J h 1 x i 1
    let B := fun x y => Bridge.M J h 1 b (Pi.single i 1) x y
    K z * B x y ≤ 2 * (K y * B x z + K x * B z y) := by
  intro K B
  have hf : Pair.Flat b (1 : (V → SpinSpace N) → ℝ) := Pair.flat_of_eq fun _ _ _ => rfl
  have hw (j : V) : 0 ≤ (Pi.single i 1 : V → ℝ) j := by
    rw [Pi.single_apply]
    split <;> simp
  exact of_signed (K := K) (B := B)
    (Wick.mass_pos continuous_const (fun _ => one_pos) (fun _ => one_ne_zero))
    (fun t => Wick.through_nonneg hJ0 (fun _ => zero_le_one) t i 1)
    (Bridge.M_nonneg hJ hJ0 contDiff_const (fun _ => zero_le_one) hf hz hw)
    (Bridge.M_symm hJ contDiff_const hf hz _) (signed hJ hJ0 hz i) x y z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix
