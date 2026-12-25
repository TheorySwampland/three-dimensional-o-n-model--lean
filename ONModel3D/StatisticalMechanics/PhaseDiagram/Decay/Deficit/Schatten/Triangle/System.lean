module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.Four
public import Mathlib.Analysis.Complex.Norm

/-! Complex combinations of two systems of vectors with Bessel's inequality, their square and
fourth order norms, and the pairings of a matrix with such systems, slow/triangle.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

theorem Bessel.complex {u : ι → m → ℝ} (hu : Bessel u) (x : m → ℂ) :
    ∑ i, ‖∑ k, (u i k : ℂ) * x k‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 := by
  have h (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 := hu fun k => (x k).re
  have h2 := hu fun k => (x k).im
  simp only [dotProduct, ← sq] at h1 h2
  simp only [h, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Finset.sum_add_distrib]
  exact add_le_add h1 h2

theorem Bessel.single {u : ι → m → ℝ} (hu : Bessel u) (i : ι) (x : m → ℂ) :
    ‖∑ k, (u i k : ℂ) * x k‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
  (Finset.single_le_sum (f := fun i => ‖∑ k, (u i k : ℂ) * x k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hu.complex x)

/-- Cauchy's inequality for a complex sum. -/
theorem norm_sum_mul_sq_le' (y w : ι → ℂ) :
    ‖∑ i, y i * w i‖ ^ 2 ≤ (∑ i, ‖y i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  gcongr
  exact (_root_.norm_sum_le _ _).trans_eq (by simp only [norm_mul])

/-- The combinations of a system with Bessel's inequality. -/
theorem Bessel.dual {u : ι → m → ℝ} (hu : Bessel u) (y : ι → ℂ) :
    ∑ k, ‖∑ i, (u i k : ℂ) * y i‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := by
  set w : m → ℂ := fun k => ∑ i, (u i k : ℂ) * y i with hw
  have h : ((∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ) = ∑ i, y i * ∑ k, (u i k : ℂ) * star (w k) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.conj_mul', mul_comm, ← starRingEnd_apply]
    conv_lhs => rw [hw]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ k, ‖w k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ k, ‖w k‖ ^ 2) ^ 2 ≤ (∑ i, ‖y i‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 := by
    have g := norm_sum_mul_sq_le' y fun i => ∑ k, (u i k : ℂ) * star (w k)
    rw [← h, Complex.norm_real, Real.norm_of_nonneg h0] at g
    refine g.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact (hu.complex fun k => star (w k)).trans_eq (by simp only [norm_star])
  rcases h0.eq_or_lt with g | g
  · rw [← g]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [← sq]) g

/-- The matrix with given coefficients between two systems. -/
def assemble (c : ι → ℂ) (u : ι → m → ℝ) (v : ι → n → ℝ) : Matrix m n ℂ :=
  Matrix.of fun x y => ∑ i, c i * ((u i x : ℂ) * v i y)

theorem Bessel.entry {v : ι → n → ℝ} (hv : Bessel v) (i : ι) :
    ∑ y, ‖(v i y : ℂ)‖ ^ 2 ≤ 1 := by
  refine le_trans (le_of_eq ?_) (hv.self_le i)
  exact Finset.sum_congr rfl fun y _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

theorem frob_assemble_le {u : ι → m → ℝ} {v : ι → n → ℝ} (hu : Bessel u) (hv : Bessel v)
    (c : ι → ℂ) : frob (assemble c u v) ≤ ∑ i, ‖c i‖ ^ 2 := by
  calc frob (assemble c u v) = ∑ y, ∑ x, ‖∑ i, (u i x : ℂ) * (c i * v i y)‖ ^ 2 := by
        rw [frob, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [assemble, of_apply]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ y, ∑ i, ‖c i * v i y‖ ^ 2 := Finset.sum_le_sum fun y _ => hu.dual _
    _ = ∑ i, ‖c i‖ ^ 2 * ∑ y, ‖(v i y : ℂ)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [norm_mul, mul_pow, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (hv.entry i)

theorem frob_assemble_mul_le {u : ι → m → ℝ} {v : ι → n → ℝ} (hu : Bessel u) (hv : Bessel v)
    (c : ι → ℂ) :
    frob ((assemble c u v)ᴴ * assemble c u v) ≤ ∑ i, ‖c i‖ ^ 4 := by
  let X : ι → ι → ℂ := fun i j => star (c i) * c j * ((u i ⬝ᵥ u j : ℝ) : ℂ)
  have e (a b : n) : ((assemble c u v)ᴴ * assemble c u v) a b =
      ∑ i, (v i a : ℂ) * ∑ j, (v j b : ℂ) * X i j := by
    simp only [Matrix.mul_apply, conjTranspose_apply, assemble, of_apply, star_sum,
      Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [X, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hX (i j : ι) : ‖X i j‖ ^ 2 ≤ (‖c i‖ ^ 4 + ‖c j‖ ^ 4) / 2 * (u i ⬝ᵥ u j) ^ 2 := by
    simp only [X, norm_mul, norm_star, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (‖c i‖ ^ 2 - ‖c j‖ ^ 2)]
  have hs (i : ι) : ∑ j, (u i ⬝ᵥ u j) ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((hu (u i)).trans (hu.self_le i))
    exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_comm]
  have h1 : ∑ i, ∑ j, ‖c i‖ ^ 4 * (u i ⬝ᵥ u j) ^ 2 ≤ ∑ i, ‖c i‖ ^ 4 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (hs i)
  have h2 : ∑ i, ∑ j, ‖c j‖ ^ 4 * (u i ⬝ᵥ u j) ^ 2 =
      ∑ i, ∑ j, ‖c i‖ ^ 4 * (u i ⬝ᵥ u j) ^ 2 := by
    rw [Finset.sum_comm]
    simp only [dotProduct_comm]
  calc _ = ∑ b, ∑ a, ‖∑ i, (v i a : ℂ) * ∑ j, (v j b : ℂ) * X i j‖ ^ 2 := by
        rw [frob, Finset.sum_comm]
        simp only [e]
    _ ≤ ∑ b, ∑ i, ‖∑ j, (v j b : ℂ) * X i j‖ ^ 2 := Finset.sum_le_sum fun b _ => hv.dual _
    _ = ∑ i, ∑ b, ‖∑ j, (v j b : ℂ) * X i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 := Finset.sum_le_sum fun i _ => hv.dual _
    _ ≤ ∑ i, ∑ j, (‖c i‖ ^ 4 + ‖c j‖ ^ 4) / 2 * (u i ⬝ᵥ u j) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hX i j
    _ = (∑ i, ∑ j, ‖c i‖ ^ 4 * (u i ⬝ᵥ u j) ^ 2 +
        ∑ i, ∑ j, ‖c j‖ ^ 4 * (u i ⬝ᵥ u j) ^ 2) / 2 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by rw [h2]; linarith

/-- The pairing of a complex matrix with two real vectors. -/
def pairing (x : m → ℝ) (y : n → ℝ) (N : Matrix m n ℂ) : ℂ :=
  ∑ a, (x a : ℂ) * ∑ b, (y b : ℂ) * N a b

theorem sum_pairing_sq_le {x : ι → m → ℝ} {y : ι → n → ℝ} (hx : Bessel x) (hy : Bessel y)
    (N : Matrix m n ℂ) : ∑ j, ‖pairing (x j) (y j) N‖ ^ 2 ≤ frob N := by
  calc _ ≤ ∑ j, ∑ a, ‖∑ b, (y j b : ℂ) * N a b‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hx.single j _
    _ = ∑ a, ∑ j, ‖∑ b, (y j b : ℂ) * N a b‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun a _ => hy.complex _

theorem sum_pairing_four_le {x : ι → m → ℝ} {y : ι → n → ℝ} (hx : Bessel x) (hy : Bessel y)
    (N : Matrix m n ℂ) : ∑ j, ‖pairing (x j) (y j) N‖ ^ 4 ≤ frob (Nᴴ * N) := by
  have h (j : ι) : ‖pairing (x j) (y j) N‖ ^ 4 ≤
      ∑ a, ‖∑ b, (y j b : ℂ) * (Nᴴ * N) a b‖ ^ 2 := by
    have h1 : ((∑ a, ‖∑ b, (y j b : ℂ) * N a b‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, (y j a : ℂ) * ∑ b, (y j b : ℂ) * (Nᴴ * N) a b := by
      push_cast
      simp only [← Complex.conj_mul', map_sum, map_mul, Complex.conj_ofReal, Matrix.mul_apply,
        conjTranspose_apply, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [starRingEnd_apply]
      ring
    have h2 : 0 ≤ ∑ a, ‖∑ b, (y j b : ℂ) * N a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := hy.single j fun a => ∑ b, (y j b : ℂ) * (Nᴴ * N) a b
    rw [← h1, Complex.norm_real, Real.norm_of_nonneg h2] at h3
    refine le_trans ?_ h3
    calc _ = (‖pairing (x j) (y j) N‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hx.single j _
  calc _ ≤ ∑ j, ∑ a, ‖∑ b, (y j b : ℂ) * (Nᴴ * N) a b‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => h j
    _ = ∑ a, ∑ j, ‖∑ b, (y j b : ℂ) * (Nᴴ * N) a b‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun a _ => hy.complex _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
