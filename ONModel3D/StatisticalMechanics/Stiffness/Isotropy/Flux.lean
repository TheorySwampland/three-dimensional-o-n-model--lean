module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.DiagonalMirror
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Shear

/-! The Hermitian form of the diagonal mirror in momentum space. In the lattice
basis `e₀, e₀ + e₁, e₂` the plane consists of two coordinates, and complex
coefficients absorb the tangential phases of the levels and bond midpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open scoped ComplexConjugate

/-- Symbols of a real kernel with two spatial labels, regular off the origin. -/
structure RegularTensor (K : Fin 3 → Fin 3 → Site → ℝ) (P : Fin 3 → Fin 3 → Momentum → ℂ)
    (C : ℝ) : Prop where
  reads : ∀ i j, Reads (K i j) (P i j)
  measurable : ∀ i j, Measurable (P i j)
  bound : ∀ i j k, ‖P i j k‖ ≤ C
  hermitian : ∀ i j k, P j i k = conj (P i j k)
  continuousAt : ∀ i j, ∀ k ∈ interior zone \ {0}, ContinuousAt (P i j) k

variable {K : Fin 3 → Fin 3 → Site → ℝ} {P : Fin 3 → Fin 3 → Momentum → ℂ} {C : ℝ}

/-- One pair of sites with two coefficients each. -/
def entry (P : Fin 3 → Fin 3 → Momentum → ℂ) (a b a' b' : ℂ) (w : Site) (k : Momentum) : ℂ :=
  wave w k * (-(conj a * a' * P 1 0 k) + conj a * b' * (wave (-Pi.single 1 1) k * P 1 1 k) +
    conj b * a' * (wave (Pi.single 0 1) k * P 0 0 k) -
    conj b * b' * (wave (Pi.single 0 1 - Pi.single 1 1) k * P 0 1 k))

/-- The form of all pairs of levels. -/
def fluxWave (P : Fin 3 → Fin 3 → Momentum → ℂ) {N : ℕ} (a b : Fin N → ℂ) (k : Momentum) : ℂ :=
  ∑ i, ∑ j, entry P (a i) (b i) (a j) (b j) ![(j.val : ℤ), -(i.val : ℤ), 0] k

/-- The site of the diagonal plane with the given tangential coordinates. -/
def planeSite (z : Fin 2 → ℤ) : Site := ![z 0, z 0, z 1]

theorem wave_shear (z : Fin 2 → ℤ) (k : Momentum) :
    wave (Fin.cons 0 z : Site) k = wave (planeSite z) (shear k) := by
  obtain ⟨n, hn⟩ := exists_wrap (k 1 - k 0)
  have h₁ : (∑ i, k i * ((Fin.cons 0 z : Site) i : ℝ)) = k 1 * z 0 + k 2 * z 1 := by
    rw [Fin.sum_univ_three]
    change k 0 * ((0 : ℤ) : ℝ) + k 1 * (z 0 : ℝ) + k 2 * (z 1 : ℝ) = _
    simp
  have h₂ : (∑ i, shear k i * (planeSite z i : ℝ)) =
      k 1 * z 0 + k 2 * z 1 - ((n * z 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Fin.sum_univ_three]
    change k 0 * (z 0 : ℝ) + wrap (k 1 - k 0) * (z 0 : ℝ) + k 2 * (z 1 : ℝ) = _
    rw [hn]
    push_cast
    ring
  rw [wave, wave, h₁, h₂, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * z 0, ?_⟩
  push_cast
  ring

theorem entry_norm (h : RegularTensor K P C) (a b a' b' : ℂ) (w : Site) (k : Momentum) :
    ‖entry P a b a' b' w k‖ ≤ (‖a‖ + ‖b‖) * (‖a'‖ + ‖b'‖) * C := by
  have h₁ := mul_le_mul_of_nonneg_left (h.bound 1 0 k) (mul_nonneg (norm_nonneg a) (norm_nonneg a'))
  have h₂ := mul_le_mul_of_nonneg_left (h.bound 1 1 k) (mul_nonneg (norm_nonneg a) (norm_nonneg b'))
  have h₃ := mul_le_mul_of_nonneg_left (h.bound 0 0 k) (mul_nonneg (norm_nonneg b) (norm_nonneg a'))
  have h₄ := mul_le_mul_of_nonneg_left (h.bound 0 1 k) (mul_nonneg (norm_nonneg b) (norm_nonneg b'))
  rw [entry, norm_mul, norm_wave, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add₃_le) le_rfl).trans ?_)
  simp only [norm_neg, norm_mul, norm_wave, one_mul, RCLike.norm_conj]
  linarith

theorem measurable_entry (h : RegularTensor K P C) (a b a' b' : ℂ) (w : Site) :
    Measurable (entry P a b a' b' w) := by
  have hw (x : Site) : Measurable (wave x) := (continuous_wave x).measurable
  unfold entry
  exact (hw _).mul ((((((h.measurable 1 0).const_mul _).neg).add
    (((hw _).mul (h.measurable 1 1)).const_mul _)).add
    (((hw _).mul (h.measurable 0 0)).const_mul _)).sub
    (((hw _).mul (h.measurable 0 1)).const_mul _))

theorem integral_entry (h : RegularTensor K P C) (a b a' b' : ℂ) (w z : Site) :
    (∫ k in zone, wave z k * entry P a b a' b' w k) = (2 * (Real.pi : ℂ))^3 *
      (-(conj a * a' * K 1 0 (z + w)) + conj a * b' * K 1 1 (z + w - Pi.single 1 1) +
        conj b * a' * K 0 0 (z + w + Pi.single 0 1) -
        conj b * b' * K 0 1 (z + w + Pi.single 0 1 - Pi.single 1 1)) := by
  have hi (i j : Fin 3) (x : Site) (c : ℂ) :
      Integrable (fun k => c * (wave x k * P i j k)) (volume.restrict zone) :=
    (integrable_wave (h.reads i j).integrable x).const_mul c
  have hv (i j : Fin 3) (x : Site) (c : ℂ) : (∫ k in zone, c * (wave x k * P i j k)) =
      c * ((2 * (Real.pi : ℂ))^3 * K i j x) := by
    rw [integral_const_mul]
    exact congrArg _ ((h.reads i j).value x)
  have he (k : Momentum) : wave z k * entry P a b a' b' w k =
      (-(conj a * a')) * (wave (z + w) k * P 1 0 k) +
        conj a * b' * (wave (z + w - Pi.single 1 1) k * P 1 1 k) +
        conj b * a' * (wave (z + w + Pi.single 0 1) k * P 0 0 k) -
        conj b * b' * (wave (z + w + Pi.single 0 1 - Pi.single 1 1) k * P 0 1 k) := by
    have e₁ : wave (z + w - Pi.single 1 1) k = wave z k * wave w k * wave (-Pi.single 1 1) k := by
      rw [sub_eq_add_neg, wave_add, wave_add]
    have e₂ : wave (z + w + Pi.single 0 1 - Pi.single 1 1) k =
        wave z k * wave w k * wave (Pi.single 0 1 - Pi.single 1 1) k := by
      rw [add_sub_assoc, wave_add, wave_add]
    rw [entry, e₁, e₂, wave_add (z + w), wave_add z w]
    ring
  simp only [he]
  have h₁ : Integrable (fun k => (-(conj a * a')) * (wave (z + w) k * P 1 0 k) +
      conj a * b' * (wave (z + w - Pi.single 1 1) k * P 1 1 k)) (volume.restrict zone) :=
    (hi 1 0 _ _).add (hi 1 1 _ _)
  have h₂ : Integrable (fun k => (-(conj a * a')) * (wave (z + w) k * P 1 0 k) +
      conj a * b' * (wave (z + w - Pi.single 1 1) k * P 1 1 k) +
      conj b * a' * (wave (z + w + Pi.single 0 1) k * P 0 0 k)) (volume.restrict zone) :=
    h₁.add (hi 0 0 _ _)
  rw [integral_sub h₂ (hi 0 1 _ _), integral_add h₁ (hi 0 0 _ _),
    integral_add (hi 1 0 _ _) (hi 1 1 _ _), hv, hv, hv, hv]
  ring

/-- The diagonal form on complex coefficients. -/
theorem DiagonalPositive.complex (hK : DiagonalPositive K) {ι : Type} (S : Finset ι)
    (x : ι → Site) (hx : ∀ i ∈ S, x i 1 ≤ x i 0) (a b : ι → ℂ) :
    0 ≤ (∑ i ∈ S, ∑ j ∈ S,
      (-(conj (a i) * a j * K 1 0 (x j - exchange (x i))) +
        conj (a i) * b j * K 1 1 (x j - exchange (x i) - Pi.single 1 1) +
        conj (b i) * a j * K 0 0 (x j - exchange (x i) + Pi.single 0 1) -
        conj (b i) * b j * K 0 1 (x j - exchange (x i) + Pi.single 0 1 - Pi.single 1 1))).re := by
  refine (add_nonneg (hK S x hx (fun i => (a i).re) fun i => (b i).re)
    (hK S x hx (fun i => (a i).im) fun i => (b i).im)).trans_eq ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_mul_ofReal]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
