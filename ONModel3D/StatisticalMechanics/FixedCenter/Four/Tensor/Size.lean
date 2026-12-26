module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Gram

/-! The temporary estimates in the descent may depend on the dimension.
The important feature is uniformity under subdivision of a column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

open Stiffness.Predict (axes bessel_axes norm_lift_le)

variable {ζ : Ω → τ → κ → ℝ} {y : Column τ κ} {F : List (κ → ℝ)}

theorem abs_piece (hζ : ∀ σ a k, |ζ σ a k| ≤ 1) (hF : Bessel F) (σ : Ω) (a b : τ) :
    |piece ζ y F σ a b| ≤ F.length *
      (y.radius a * Fintype.card κ * (y.radius b * Fintype.card κ)) := by
  induction F with
  | nil => simp [piece]
  | cons f F ih =>
    rw [piece_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add (ih hF.tail) ?_)
    rw [abs_mul]
    exact mul_le_mul (y.abs_read (hζ σ) hF.head a) (y.abs_read (hζ σ) hF.head b)
      (abs_nonneg _) (mul_nonneg (y.nonneg _) (Nat.cast_nonneg _))

theorem piece_bound (hζ : ∀ σ a k, |ζ σ a k| ≤ 1) (hF : Bessel F)
    (hn : F.length ≤ Fintype.card κ) (σ : Ω) (a b : τ) :
    |piece ζ y F σ a b| ≤ (Fintype.card κ:ℝ)^3 * (y.radius a * y.radius b) := by
  have hp := y.nonneg a
  have hq := y.nonneg b
  refine (abs_piece hζ hF σ a b).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans_eq ?_
  ring

theorem cross_bound [DecidableEq κ] (hζ : ∀ σ a k, |ζ σ a k| ≤ 1)
    (L : List (Column τ κ)) (σ : Ω) (a b : τ) :
    |cross ζ L σ a b| ≤ (Fintype.card κ:ℝ)^3 * price L a b := by
  induction L with
  | nil => simp [cross_nil, price, blend]
  | cons y L ih =>
    rw [cross_cons, price_cons, mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add ih (piece_bound hζ bessel_axes (by simp [axes]) σ a b))

def ceiling (κ : Type*) [Fintype κ] (K : ℝ) :=
  (Fintype.card κ:ℝ)^3 * K + (Fintype.card κ:ℝ)^2 * K

theorem ceiling_nonneg (κ : Type*) [Fintype κ] {K : ℝ} (hK : 0 ≤ K) : 0 ≤ ceiling κ K := by
  unfold ceiling
  positivity

variable [Fintype Ω] [DecidableEq κ] [Nonempty κ]
  {q : τ → τ → ℝ} {K : ℝ} {D : τ → τ → κ → κ → ℂ} {L : List (Column τ κ)}

theorem bounds (hζ : ∀ σ a k, |ζ σ a k| ≤ 1) (hK : 0 ≤ K)
    (hF : Bessel F) (hn : F.length ≤ Fintype.card κ)
    (h : Fits ζ q K D (fun a b => price L a b + y.radius a * y.radius b))
    (σ : Ω) (a b : τ) :
    ‖((cross ζ L σ a b + piece ζ y F σ a b : ℝ) : ℂ) + lift (lifted (ζ σ)) D a b‖ ≤
        ceiling κ K ∧ |cross ζ L σ a b + piece ζ y F σ a b| ≤ ceiling κ K := by
  have hp := add_nonneg (price_nonneg L a b) (mul_nonneg (y.nonneg a) (y.nonneg b))
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hr : price L a b + y.radius a * y.radius b ≤ K := by
    linarith only [hp, h.entry a b k k, norm_nonneg (D a b k k)]
  have hx : |cross ζ L σ a b + piece ζ y F σ a b| ≤ (Fintype.card κ:ℝ)^3 * K := by
    refine (abs_add_le _ _).trans ((add_le_add (cross_bound hζ L σ a b)
      (piece_bound hζ hF hn σ a b)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  refine ⟨?_, hx.trans (le_add_of_nonneg_right (by positivity))⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx
  · have hl := norm_lift_le (D := D) (K := K) (a := a) (b := b) (η := lifted (ζ σ)) zero_le_one
      (fun i m => by rw [lifted, Complex.norm_real]; exact hζ σ i m)
      (fun k l => by linarith only [h.entry a b k l, hp])
    simpa only [mul_one] using hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
