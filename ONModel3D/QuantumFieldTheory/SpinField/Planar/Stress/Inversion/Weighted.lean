module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Sphere
import Mathlib.Algebra.QuadraticDiscriminant

/-! A signed finite combination of diameters is bounded in a mixed
exterior word by its magnetic four-point reflection norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


variable {ι : Type} [Fintype ι]

theorem weighted_sq_le (hr : G.IsReflectionPositive)
    (hs : ∀ a b : Word, reflectedPairing G a b = reflectedPairing G b a)
    (a : ι → Word) (c : ι → ℝ) (w : Word) :
    (∑ i, c i * reflectedPairing G (a i) w) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * reflectedPairing G (a i) (a j)) * reflectedPairing G w w := by
  have hp (t : ℝ) : 0 ≤
      (∑ i, ∑ j, c i * c j * reflectedPairing G (a i) (a j)) * (t * t) +
        2 * (∑ i, c i * reflectedPairing G (a i) w) * t + reflectedPairing G w w := by
    let W : Option ι → Word := fun i => i.elim w a
    let d : Option ι → ℝ := fun i => i.elim 1 (fun j => t * c j)
    have hh := Conservation.gram hr W d
    simp only [Fintype.sum_option, W, d, Option.elim, mul_one, one_mul, hs w (a _),
      Finset.sum_add_distrib] at hh
    have hdiag : ∀ i j, t * c i * (t * c j) * reflectedPairing G (a i) (a j) =
        c i * c j * reflectedPairing G (a i) (a j) * (t * t) := fun _ _ => by ring
    simp only [hdiag, ← Finset.sum_mul] at hh
    simp only [mul_assoc t, ← Finset.mul_sum] at hh
    linarith only [hh]
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  linarith only [hd]

def shellNorm (K : Kernel 2) (u : ι → Direction) (c : ι → ℝ) (h : ℝ) :=
  ∑ i, ∑ j, c i * c j * shellPair K h (u i).val (u j).val

def signedRead (P : Pairing) (x : Point 2) (u : ι → Direction) (c : ι → ℝ) (h : ℝ) :=
  ∑ i, c i * P x (u i).val h

def shellCoefficient (Δ : ℝ) (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (c : ι → ℝ)
    (j : ι × Fin 2) : ℝ :=
  c j.1 * (h ^ (2 * Δ) / (diameter hh h1 (u j.1) j.2).poleScale Δ)

def shellWord (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (j : ι × Fin 2) : Word :=
  (diameter hh h1 (u j.1) j.2).positive

theorem shell_gram
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (c : ι → ℝ) :
    (∑ i, ∑ j, shellCoefficient Δ hh h1 u c i * shellCoefficient Δ hh h1 u c j *
      reflectedPairing G (shellWord hh h1 u i) (shellWord hh h1 u j)) =
      shellNorm K u c h := by
  simp only [Fintype.sum_prod_type, shellNorm, shellPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [← paired_shell hm hc hh h1 (u i) (u j) p q]
  simp only [shellCoefficient, shellWord]
  ring

def shellScale (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : ℝ :=
  (2 : ℝ) ^ (2 * Δ) / 2 / factor Δ l (shift axisTime y)

theorem signed_read_zero
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (c : ι → ℝ) :
    signedRead (pair G Δ l y) 0 u c h = shellScale Δ l y *
      ∑ j, shellCoefficient Δ hh h1 u c j *
        reflectedPairing G (shellWord hh h1 u j) (exterior l hy ho) := by
  simp only [signedRead, pair, shellScale, Fintype.sum_prod_type, Finset.mul_sum, shellWord,
    shellCoefficient, zero_add, zero_sub]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [paired_exterior hf ht hi hl hy ho, Real.mul_rpow (by norm_num) hh.le]
  have hp := ((diameter hh h1 (u j) i).poleScale_pos Δ).ne'
  have hF := (factor_pos (y := shift axisTime y) l
    (fun t => Insertion.Radial.shift_ne (ho t).ne') Δ).ne'
  field_simp

theorem signed_square_zero
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (c : ι → ℝ) :
    signedRead (pair G Δ l y) 0 u c h ^ 2 ≤ shellScale Δ l y ^ 2 *
      (shellNorm K u c h * reflectedPairing G (exterior l hy ho) (exterior l hy ho)) := by
  rw [signed_read_zero hf ht hi hl hy ho hh h1, mul_pow, ← shell_gram hm hc hh h1]
  exact mul_le_mul_of_nonneg_left
    (weighted_sq_le hr (pairing_symm_of_frames he hf) _ _ _) (sq_nonneg _)

theorem signed_limit_zero
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (u : ι → Direction) (c : ι → ℝ)
    (hn : Tendsto (fun h => shellNorm K u c h / h ^ 6) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => signedRead (pair G Δ l y) 0 u c h / (2 * h) ^ 3) (𝓝[>] 0) (𝓝 0) := by
  let w := exterior l hy ho
  have hh := (hn.mul_const (reflectedPairing G w w)).const_mul (shellScale Δ l y ^ 2 / 64)
  rw [zero_mul, mul_zero] at hh
  have hs : Tendsto (fun h => (signedRead (pair G Δ l y) 0 u c h / (2 * h) ^ 3) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hh
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hmem
    rw [div_pow]
    refine (div_le_div_of_nonneg_right
      (signed_square_zero hm hc he hr hf ht hi hl hy ho hmem.1 hmem.2 u c) (sq_nonneg _)).trans_eq ?_
    dsimp only [w]
    have hp := hmem.1
    field_simp
    ring
  have ht' := hs.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at ht'
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr ht'

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
