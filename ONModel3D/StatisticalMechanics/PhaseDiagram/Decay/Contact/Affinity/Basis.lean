module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! A trace-zero Hermitian form has an orthonormal basis of isotropic vectors, obtained from
its eigenbasis by the discrete Fourier transform, dimer-hit/color-wick.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Matrix
open scoped ComplexConjugate


variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A unitary matrix all of whose entries have the same modulus. -/
theorem exists_flat [Nonempty κ] : ∃ Φ : Matrix κ κ ℂ, Φᴴ * Φ = 1 ∧
    ∀ a j, conj (Φ a j) * Φ a j = (Fintype.card κ : ℂ)⁻¹ := by
  have hn : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
  let s : κ ≃ ZMod (Fintype.card κ) := Fintype.equivOfCardEq (by rw [ZMod.card])
  have hc : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr : ((√(Fintype.card κ : ℝ) : ℝ) : ℂ) * (√(Fintype.card κ : ℝ) : ℝ) = Fintype.card κ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hi : ((√(Fintype.card κ : ℝ) : ℝ) : ℂ)⁻¹ * ((√(Fintype.card κ : ℝ) : ℝ) : ℂ)⁻¹ =
      (Fintype.card κ : ℂ)⁻¹ := by rw [← mul_inv, hr]
  have hp (x : ZMod (Fintype.card κ)) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [AddChar.map_neg_eq_conj]
  refine ⟨Matrix.of fun a j => (√(Fintype.card κ : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (s a * s j), ?_,
    fun a j => ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, hp]
    have h1 (a : κ) : (√(Fintype.card κ : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(s a * s i)) *
        ((√(Fintype.card κ : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (s a * s j)) =
        (Fintype.card κ : ℂ)⁻¹ * ZMod.stdAddChar (s a * (s j - s i)) := by
      rw [show s a * (s j - s i) = -(s a * s i) + s a * s j by ring, AddChar.map_add_eq_mul, ← hi]
      ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum,
      s.sum_comp fun x => ZMod.stdAddChar (x * (s j - s i)),
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card, Matrix.one_apply]
    by_cases h : i = j
    · simp [h, hc]
    · have h' : s j - s i ≠ 0 := sub_ne_zero.mpr fun hh => h (s.injective hh).symm
      simp [h, h']
  · simp only [Matrix.of_apply, map_mul, map_inv₀, Complex.conj_ofReal, hp]
    rw [mul_mul_mul_comm, hi, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
      mul_one]

theorem norm_of_unitary {G : Matrix κ κ ℂ} (h : Gᴴ * G = 1) (F : κ → ℂ) :
    ∑ a, ‖∑ c, G a c * F c‖ ^ 2 = ∑ c, ‖F c‖ ^ 2 := by
  have h1 : star (G *ᵥ F) ⬝ᵥ (G *ᵥ F) = star F ⬝ᵥ F := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
  have h2 (x : κ → ℂ) : star x ⬝ᵥ x = ((∑ c, ‖x c‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h2, h2] at h1
  exact_mod_cast h1

/-- An orthonormal basis on which the real part of a trace-zero form vanishes. -/
theorem exists_isotropic (M : κ → κ → ℂ) (hM : (∑ c, M c c).re = 0) :
    ∃ g : κ → κ → ℂ, (∀ F : κ → ℂ, ∑ a, ‖∑ c, g a c * F c‖ ^ 2 = ∑ c, ‖F c‖ ^ 2) ∧
      ∀ a, (∑ c, ∑ d, conj (g a c) * g a d * M c d).re = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨fun _ _ => 0, fun F => by simp, fun a => (hκ.false a).elim⟩
  obtain ⟨Φ, hΦ, hf⟩ := exists_flat (κ := κ)
  let H : Matrix κ κ ℂ := Matrix.of M + (Matrix.of M)ᴴ
  have hH : H.IsHermitian := Matrix.isHermitian_add_transpose_self _
  let W : Matrix κ κ ℂ := hH.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hd : Wᴴ * H * W = diagonal fun j => (hH.eigenvalues j : ℂ) := by
    have h0 := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h0
  have ht : (∑ j, (hH.eigenvalues j : ℂ)) = 0 := by
    refine hH.trace_eq_sum_eigenvalues.symm.trans ?_
    apply Complex.ext
    · simp only [H, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_add_distrib, Complex.add_re,
        Complex.re_sum, Complex.conj_re, Complex.zero_re] at hM ⊢
      linarith
    · simp only [H, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_add_distrib, Complex.add_im,
        Complex.im_sum, Complex.conj_im, Complex.zero_im, Finset.sum_neg_distrib, add_neg_cancel]
  have hG : (Φ * Wᵀ)ᴴ * (Φ * Wᵀ) = 1 := by
    have h1 : Wᵀᴴ * Wᵀ = 1 := by
      have h2 := mul_eq_one_comm.mp hW
      have h3 := congrArg Matrix.transpose h2
      rwa [Matrix.transpose_mul, Matrix.transpose_one] at h3
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ, hΦ, Matrix.one_mul, h1]
  refine ⟨fun a c => (Φ * Wᵀ) a c, norm_of_unitary hG, fun a => ?_⟩
  have hz : (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * H c d) = 0 := by
    have h1 (d : κ) : (Φ * Wᵀ) a d = (W *ᵥ Φ a) d := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h2 : star (W *ᵥ Φ a) ⬝ᵥ (H *ᵥ (W *ᵥ Φ a)) = star (Φ a) ⬝ᵥ ((Wᴴ * H * W) *ᵥ Φ a) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have h3 : star (W *ᵥ Φ a) ⬝ᵥ (H *ᵥ (W *ᵥ Φ a)) =
        ∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * H c d := by
      simp only [h1]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by
        rw [Pi.star_apply, RCLike.star_def]
        ring
    rw [← h3, h2, hd, dotProduct]
    simp only [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
    have h4 (j : κ) : conj (Φ a j) * ((hH.eigenvalues j : ℂ) * Φ a j) =
        (Fintype.card κ : ℂ)⁻¹ * (hH.eigenvalues j : ℂ) := by
      rw [← hf a j]
      ring
    rw [Finset.sum_congr rfl fun j _ => h4 j, ← Finset.mul_sum, ht, mul_zero]
  have h2 : (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * H c d).re =
      2 * (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * M c d).re := by
    have h3 : (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * H c d) =
        (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * M c d) +
          conj (∑ c, ∑ d, conj ((Φ * Wᵀ) a c) * (Φ * Wᵀ) a d * M c d) := by
      simp only [H, Matrix.add_apply, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_add,
        Finset.sum_add_distrib, map_sum, map_mul, Complex.conj_conj]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [h3, Complex.add_re, Complex.conj_re]
    ring
  rw [hz, Complex.zero_re] at h2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
