module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Threshold

/-! A block high-pass bound implies a full variational bound.
The loss consists of the original error and the diagonal sum of the block
averages. No orthogonality of the block operator is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

def low (K D : Matrix T T ℝ) (i : T) : ℝ := ((1 - D) * K * (1 - D)ᵀ : Matrix T T ℝ) i i

def size (K D : Matrix T T ℝ) (e : ℝ) : ℝ := e + ∑ i, low K D i

def lowTail (K D : Matrix T T ℝ) (v : ℝ) : ℝ := ∑ i, max (low K D i - v) 0

structure Scale (K D : Matrix T T ℝ) (L e : ℝ) : Prop where
  nonneg : 0 ≤ L
  norm : ∀ v : T → ℝ, (∑ x, (D.mulVec v x)^2) ≤ 4 * ∑ x, (v x)^2
  bound : Spectral.Bound (D * K * Dᵀ) L e

theorem of_high {k R : ℕ} {K : Matrix (PhaseDiagram.DyadicTorus k) (PhaseDiagram.DyadicTorus k) ℝ}
    (hL : 0 ≤ L) (hR : 0 < R) (hb : Spectral.Bound (Spectral.high R K) L e) :
    Scale K (Spectral.difference R) L e :=
  ⟨hL, Spectral.difference_norm hR, hb⟩

omit [DecidableEq T] in
theorem compressed (hK : K.PosSemidef) (D : Matrix T T ℝ) : (D * K * Dᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same D

theorem compress_gram (hK : K.PosSemidef) (D : Matrix T T ℝ) :
    (root hK * Dᵀ)ᵀ * (root hK * Dᵀ) = D * K * Dᵀ := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (root hK)ᵀ,
    root_gram, Matrix.mul_assoc]

theorem low_energy (hK : K.PosSemidef) (D : Matrix T T ℝ) (i : T) :
    energy ((root hK * (1 - D)ᵀ).col i) = low K D i := by
  rw [energy_col, compress_gram, low]

theorem low_nonneg (hK : K.PosSemidef) (D : Matrix T T ℝ) (i : T) :
    0 ≤ low K D i := (compressed hK (1 - D)).diag_nonneg

theorem lowTail_nonneg (K D : Matrix T T ℝ) (v : ℝ) :
    0 ≤ lowTail K D v := sum_nonneg fun _ _ => le_max_right _ _

omit [DecidableEq T] in
theorem Scale.error_nonneg (h : Scale K D L e) : 0 ≤ e := by
  have hb := h.bound (fun _ : Empty => fun _ => 0) (by intro; simp)
  simpa only [Spectral.test, Finset.sum_empty, Finset.univ_eq_empty, Fintype.card_eq_zero,
    Nat.cast_zero, mul_zero, zero_add] using hb

theorem Scale.size_nonneg (h : Scale K D L e) (hK : K.PosSemidef) : 0 ≤ size K D e :=
  add_nonneg h.error_nonneg (sum_nonneg fun i _ => low_nonneg hK D i)

omit [DecidableEq T] in
theorem family_le {I : Type} [Fintype I] {Q : I → T → ℝ} (hq : Spectral.Contract Q)
    (A : Matrix T T ℝ) : ∑ i, energy (A *ᵥ Q i) ≤ mass A := by
  simp only [energy, mass, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine sum_le_sum fun x _ => ?_
  simpa only [mul_comm (Q _ _)] using hq.norm (fun y => A x y)

theorem Scale.full (h : Scale K D L e) (hK : K.PosSemidef) :
    Spectral.Bound K (2 * L) (2 * size K D e) := by
  intro I _ Q hQ
  have h1 := h.bound Q hQ
  rw [test_eq] at h1
  have h2 := family_le hQ (root hK * (1 - D)ᵀ)
  rw [mass_col] at h2
  simp only [low_energy] at h2
  have hs (i : I) : Q i ⬝ᵥ K *ᵥ Q i ≤ 2 * (Q i ⬝ᵥ (D * K * Dᵀ) *ᵥ Q i) +
      2 * energy ((root hK * (1 - D)ᵀ) *ᵥ Q i) := by
    have ha : root hK = root hK * Dᵀ + root hK * (1 - D)ᵀ := by
      rw [← Matrix.mul_add, transpose_sub, transpose_one, add_sub_cancel, Matrix.mul_one]
    rw [← root_energy hK]
    conv_lhs => rw [ha, add_mulVec]
    exact (energy_add _ _).trans_eq (by rw [energy_mulVec (root hK * Dᵀ), compress_gram])
  rw [test_eq]
  refine (sum_le_sum fun i _ => hs i).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, size]
  linarith only [h1, h2]

theorem Scale.trace_le (h : Scale K D L e) (hK : K.PosSemidef) :
    (upper hK (4 * L)).trace ≤ 4 * size K D e := by
  have ht := upper_trace hK (h.full hK)
  rwa [← mul_assoc, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
