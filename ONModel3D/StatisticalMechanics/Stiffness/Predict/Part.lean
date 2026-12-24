module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Step
import Mathlib.Tactic

/-! The rank-one parts of a vector covariance, continuity/real-wick.md, lines
21–49. Every part is a multiple of the identity on the vectors and is split
along directions with the Bessel inequality. One complex direction adds a
rank-one edge weight whose root mean square is at most twice the part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

/-- The pairing of two real vectors. -/
def dot (f x : κ → ℝ) : ℝ := ∑ k, f k * x k

theorem dot_linear (c s : ℝ) (f g x : κ → ℝ) :
    dot (fun k => c * f k + s * g k) x = c * dot f x + s * dot g x := by
  simp only [dot, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem read_dot (ζ : τ → κ → ℝ) (y : τ → ℝ) (f : κ → ℝ) (a : τ) :
    read ζ (fun a k => y a * f k) a = y a * dot f (ζ a) := by
  simp only [read, dot, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem abs_dot_le {f x : κ → ℝ} (hf : ∀ k, |f k| ≤ 1) (hx : ∀ k, |x k| ≤ 1) :
    |dot f x| ≤ Fintype.card κ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact (mul_le_mul (hf k) (hx k) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- A list of vectors with the Bessel inequality. -/
def Bessel (F : List (κ → ℝ)) : Prop :=
  ∀ x : κ → ℝ, (F.map fun f => dot f x ^ 2).sum ≤ ∑ k, x k ^ 2

theorem Bessel.tail {f : κ → ℝ} {F : List (κ → ℝ)} (h : Bessel (f :: F)) : Bessel F := fun x => by
  have := h x
  rw [List.map_cons, List.sum_cons] at this
  linarith [sq_nonneg (dot f x)]

theorem Bessel.head {f : κ → ℝ} {F : List (κ → ℝ)} (h : Bessel (f :: F)) : ∑ k, f k ^ 2 ≤ 1 := by
  have h1 := h f
  rw [List.map_cons, List.sum_cons] at h1
  have h2 : 0 ≤ (F.map fun g => dot g f ^ 2).sum := List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  have h3 : dot f f = ∑ k, f k ^ 2 := sum_congr rfl fun k _ => by ring
  rw [h3] at h1
  have h4 : 0 ≤ ∑ k, f k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  nlinarith

theorem Bessel.rotate {f g : κ → ℝ} {F : List (κ → ℝ)} (h : Bessel (f :: g :: F)) {c s : ℝ}
    (hc : c ^ 2 + s ^ 2 = 1) : Bessel ((fun k => c * f k + s * g k) ::
      (fun k => -s * f k + c * g k) :: F) := fun x => by
  have := h x
  simp only [List.map_cons, List.sum_cons, dot_linear] at this ⊢
  have e : (c * dot f x + s * dot g x) ^ 2 + (-s * dot f x + c * dot g x) ^ 2 =
      dot f x ^ 2 + dot g x ^ 2 := by
    linear_combination (dot f x ^ 2 + dot g x ^ 2) * hc
  linarith

theorem abs_le_one_of_sum {f : κ → ℝ} (h : ∑ k, f k ^ 2 ≤ 1) (k : κ) : |f k| ≤ 1 := by
  have := single_le_sum (f := fun k => f k ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)
  exact (sq_le_one_iff_abs_le_one _).mp (this.trans h)

/-- The coordinate vectors. -/
def axes (κ : Type*) [Fintype κ] [DecidableEq κ] : List (κ → ℝ) :=
  (univ : Finset κ).toList.map fun k => Pi.single k 1

theorem sum_axes [DecidableEq κ] (F : (κ → ℝ) → ℝ) :
    ((axes κ).map F).sum = ∑ k, F (Pi.single k 1) := by
  rw [axes, List.map_map]
  exact sum_map_toList _ _

theorem dot_single [DecidableEq κ] (k : κ) (x : κ → ℝ) : dot (Pi.single k 1) x = x k := by
  simp [dot, Pi.single_apply]

theorem bessel_axes [DecidableEq κ] : Bessel (axes κ) := fun x => by
  rw [sum_axes]
  simp only [dot_single, le_refl]

/-- The cross weight of the parts in `L`. -/
def cross (ζ : Ω → τ → κ → ℝ) (L : List (τ → ℝ)) (σ : Ω) (a b : τ) : ℝ :=
  blend L a b * ∑ k, ζ σ a k * ζ σ b k

/-- The cross weight of one part in the directions `F`. -/
def block (ζ : Ω → τ → κ → ℝ) (y : τ → ℝ) (F : List (κ → ℝ)) (σ : Ω) (a b : τ) : ℝ :=
  y a * y b * (F.map fun f => dot f (ζ σ a) * dot f (ζ σ b)).sum

variable {ζ : Ω → τ → κ → ℝ}

theorem cross_cons [DecidableEq κ] (y : τ → ℝ) (L : List (τ → ℝ)) :
    cross ζ (y :: L) = fun σ a b => cross ζ L σ a b + block ζ y (axes κ) σ a b := by
  funext σ a b
  simp only [cross, block, blend, sum_axes, dot_single]
  ring

theorem abs_block_le {y : τ → ℝ} (hy : ∀ a, 0 ≤ y a) (hζ : ∀ σ a k, |ζ σ a k| ≤ 1)
    {F : List (κ → ℝ)} (hF : Bessel F) (σ : Ω) (a b : τ) :
    |block ζ y F σ a b| ≤ y a * y b * Fintype.card κ := by
  have h1 (a : τ) : (F.map fun f => dot f (ζ σ a) ^ 2).sum ≤ Fintype.card κ :=
    (hF (ζ σ a)).trans ((sum_le_card_nsmul _ _ 1 fun k _ =>
      (sq_le_one_iff_abs_le_one _).mpr (hζ σ a k)).trans_eq (by simp))
  have h2 (F : List (κ → ℝ)) : 2 * |(F.map fun f => dot f (ζ σ a) * dot f (ζ σ b)).sum| ≤
      (F.map fun f => dot f (ζ σ a) ^ 2).sum + (F.map fun f => dot f (ζ σ b) ^ 2).sum := by
    induction F with
    | nil => simp
    | cons f F ih =>
      simp only [List.map_cons, List.sum_cons]
      have h3 : 2 * |dot f (ζ σ a) * dot f (ζ σ b)| ≤ dot f (ζ σ a) ^ 2 + dot f (ζ σ b) ^ 2 := by
        rw [abs_mul, ← sq_abs (dot f (ζ σ a)), ← sq_abs (dot f (ζ σ b))]
        nlinarith [sq_nonneg (|dot f (ζ σ a)| - |dot f (ζ σ b)|)]
      have := abs_add_le (dot f (ζ σ a) * dot f (ζ σ b))
        (F.map fun f => dot f (ζ σ a) * dot f (ζ σ b)).sum
      linarith
  rw [block, abs_mul, abs_of_nonneg (mul_nonneg (hy a) (hy b))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hy a) (hy b))
  linarith [h2 F, h1 a, h1 b]

section Fits

variable [Fintype Ω]

/-- The root mean square of an edge weight over all readings. -/
def rms (ζ : Ω → τ → κ → ℝ) (D : τ → τ → κ → κ → ℂ) (a b : τ) : ℝ :=
  √(avg fun σ => ‖lift (lifted (ζ σ)) D a b‖ ^ 2)

/-- An edge weight for which twice the weight `r` is still to be spent. -/
structure Fits (ζ : Ω → τ → κ → ℝ) (q : τ → τ → ℝ) (K : ℝ) (D : τ → τ → κ → κ → ℂ)
    (r : τ → τ → ℝ) : Prop where
  symm : ∀ a b k l, D a b k l = D b a l k
  mean : ∀ a b, a ≠ b → rms ζ D a b + 2 * r a b ≤ q a b
  entry : ∀ a b k l, ‖D a b k l‖ + 2 * r a b ≤ K

variable {q : τ → τ → ℝ} {K : ℝ} {D : τ → τ → κ → κ → ℂ} {r r' : τ → τ → ℝ}

theorem Fits.mono (h : Fits ζ q K D r) (hr : ∀ a b, r' a b ≤ r a b) : Fits ζ q K D r' :=
  ⟨h.symm, fun a b hab => by linarith [h.mean a b hab, hr a b],
    fun a b k l => by linarith [h.entry a b k l, hr a b]⟩

/-- The last direction of a part. -/
theorem Fits.spend (h : Fits ζ q K D r) {y : τ → ℝ} (hy : ∀ a, 0 ≤ y a) {f : κ → ℝ}
    (hf : ∑ k, f k ^ 2 ≤ 1) (hζ : ∀ a b, a ≠ b → ∀ f : κ → ℝ, ∑ k, f k ^ 2 ≤ 1 →
      avg (fun σ => dot f (ζ σ a) ^ 2 * dot f (ζ σ b) ^ 2) ≤ 1) {e : ℂ} (he : ‖e‖ = 1)
    (hr : ∀ a b, r a b = r' a b + y a * y b) :
    Fits ζ q K (fun a b k l => D a b k l +
      (1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ))) r' := by
  have he2 : ‖1 - e ^ 2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_pow, he]; norm_num)
  refine ⟨fun a b k l => by rw [h.symm]; ring, fun a b hab => ?_, fun a b k l => ?_⟩
  · have e1 (σ : Ω) : lift (lifted (ζ σ)) (fun a b k l => D a b k l +
        (1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ))) a b =
          lift (lifted (ζ σ)) D a b +
            (1 - e ^ 2) * ((y a * dot f (ζ σ a) * (y b * dot f (ζ σ b)) : ℝ) : ℂ) := by
      rw [← read_dot (ζ σ) y f a, ← read_dot (ζ σ) y f b]
      simp only [lift, mul_add, sum_add_distrib, read, Complex.ofReal_mul, Complex.ofReal_sum,
        sum_mul_sum]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by simp only [lifted]; ring
    have h1 : rms ζ (fun a b k l => D a b k l +
        (1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ))) a b ≤
          rms ζ D a b + 2 * (y a * y b) := by
      have hyy := mul_nonneg (hy a) (hy b)
      have h2 : √(avg fun σ => (2 * |y a * dot f (ζ σ a) * (y b * dot f (ζ σ b))|) ^ 2) ≤
          2 * (y a * y b) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have e2 (σ : Ω) : (2 * |y a * dot f (ζ σ a) * (y b * dot f (ζ σ b))|) ^ 2 =
            (2 * (y a * y b)) ^ 2 * (dot f (ζ σ a) ^ 2 * dot f (ζ σ b) ^ 2) := by
          rw [mul_pow, sq_abs]
          ring
        simp only [e2, avg_const_mul]
        exact mul_le_of_le_one_right (sq_nonneg _) (hζ a b hab f hf)
      refine le_trans ?_ ((sqrt_avg_add_le (fun σ => ‖lift (lifted (ζ σ)) D a b‖)
        fun σ => 2 * |y a * dot f (ζ σ a) * (y b * dot f (ζ σ b))|).trans (add_le_add le_rfl h2))
      refine Real.sqrt_le_sqrt (avg_mono fun σ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
    have := h.mean a b hab
    rw [hr] at this
    linarith
  · have h1 := h.entry a b k l
    rw [hr] at h1
    have h2 : ‖(1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ))‖ ≤ 2 * (y a * y b) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hy a), abs_of_nonneg (hy b)]
      refine mul_le_mul he2 (mul_le_mul ?_ ?_ ?_ (hy a)) ?_ zero_le_two
      · exact mul_le_of_le_one_right (hy a) (abs_le_one_of_sum hf k)
      · exact mul_le_of_le_one_right (hy b) (abs_le_one_of_sum hf l)
      · exact mul_nonneg (hy b) (abs_nonneg _)
      · exact mul_nonneg (mul_nonneg (hy a) (abs_nonneg _)) (mul_nonneg (hy b) (abs_nonneg _))
    have := norm_add_le (D a b k l) ((1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ)))
    linarith

end Fits

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
