module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Nuclear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Rank
public import UniqueCFT.Entropy.SSA.Definition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Entropy of a normalized amplitude from nearby nuclear matrices

At each level an approximation of controlled nuclear size bounds the tail of
the Schmidt weights. A pair of vectors gives the lower bound on the first one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open Real MeasureTheory Set Matrix
open UniqueCFT.Entropy (entropy entropy_eq trace_eq)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem dot_inner (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

theorem parseval (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x y : ι → ℝ) :
    x ⬝ᵥ y = ∑ i, (x ⬝ᵥ (b i).ofLp) * ((b i).ofLp ⬝ᵥ y) := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [dot_inner] at h
  exact h.symm

theorem gram (G : Matrix ι κ ℝ) (x y : ι → ℝ) :
    (x ᵥ* G) ⬝ᵥ (y ᵥ* G) = x ⬝ᵥ (G * Gᴴ) *ᵥ y := by
  rw [← mulVec_mulVec,dotProduct_mulVec,conjTranspose_eq_transpose_of_trivial,mulVec_transpose]

theorem trace_gram (G : Matrix ι κ ℝ) : (G * Gᴴ).trace = pair G G := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial,pair]

/-- One theorem for the bounded and the small case. The level `V` is free. -/
theorem entropy_le [DecidableEq ι] (G : Matrix ι κ ℝ) (hG : pair G G = 1) {ε V U : ℝ} {R : ℝ → ℝ}
    (hV : 0 ≤ V) (hU : V ≤ U) (hn : log (Fintype.card ι) ≤ 4*U)
    (hR : IntervalIntegrable R volume V U)
    (ha : ∃ a b, a ⬝ᵥ a ≤ 1 ∧ b ⬝ᵥ b ≤ 1 ∧ 1 - (a ⬝ᵥ G *ᵥ b)^2 ≤ ε)
    (hF : ∀ u ∈ Icc V U, ∃ F, Nuclear F (exp u) ∧
      pair (G - F) (G - F) + 2 * exp (-u) ≤ R u) :
    entropy (G * Gᴴ) ≤ 9 * V * ε + exp (-V) + 8 * ∫ u in V..U, R u := by
  have hp : (G * Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose G
  have hh := hp.isHermitian
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let l := hh.eigenvalues₀
  let v (i : Fin (Fintype.card ι)) : ι → ℝ := (hh.eigenvectorBasis (e i)).ofLp
  have hle (i : Fin (Fintype.card ι)) : hh.eigenvalues (e i) = l i := by
    change hh.eigenvalues₀ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have hl : Antitone l := hh.eigenvalues₀_antitone
  have h0 (i) : 0 ≤ l i := by
    rw [← hle]
    exact hp.eigenvalues_nonneg _
  have h1 : ∑ i, l i = 1 := by
    rw [← hG,← trace_gram,trace_eq hh,← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (hle i).symm
  have hs : entropy (G * Gᴴ) = ∑ i, negMulLog (l i) := by
    rw [entropy_eq hh,← Finset.sum_neg_distrib,← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [hle,negMulLog,neg_mul]
  have hev (i) : (G * Gᴴ) *ᵥ v i = l i • v i := by
    rw [← hle]
    exact hh.mulVec_eigenvectorBasis (e i)
  have hv (i j) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp hh.eigenvectorBasis.orthonormal (e i) (e j)
    rw [dot_inner] at h
    simpa only [e.injective.eq_iff] using h
  have hw (i j) : (v i ᵥ* G) ⬝ᵥ (v j ᵥ* G) = if i = j then l i else 0 := by
    rw [gram,hev,dotProduct_smul,hv,smul_eq_mul]
    split_ifs with h
    · rw [h,mul_one]
    exact mul_zero _
  have hε (i : Fin (Fintype.card ι)) (hi : (i:ℕ) = 0) : 1 - l i ≤ ε := by
    obtain ⟨a,b,ha,hb,hab⟩ := ha
    have hq : a ⬝ᵥ (G * Gᴴ) *ᵥ a ≤ l i := by
      rw [parseval hh.eigenvectorBasis,← e.sum_comp]
      have hle' (j) : (a ⬝ᵥ v j) * (v j ⬝ᵥ (G * Gᴴ) *ᵥ a) ≤ l i * ((a ⬝ᵥ v j) * (v j ⬝ᵥ a)) := by
        have hsw : v j ⬝ᵥ (G * Gᴴ) *ᵥ a = l j * (v j ⬝ᵥ a) := by
          rw [← gram,dotProduct_comm,gram,hev,dotProduct_smul,smul_eq_mul,dotProduct_comm a]
        rw [hsw,dotProduct_comm a]
        have hij : l j ≤ l i := hl (Fin.mk_le_mk.mpr (by omega : (i:ℕ) ≤ j))
        nlinarith only [mul_le_mul_of_nonneg_right hij (sq_nonneg (v j ⬝ᵥ a))]
      refine (Finset.sum_le_sum fun j _ => hle' j).trans ?_
      rw [← Finset.mul_sum]
      have hpv := parseval hh.eigenvectorBasis a a
      rw [← e.sum_comp] at hpv
      change l i * ∑ j, (a ⬝ᵥ (hh.eigenvectorBasis (e j)).ofLp) *
        ((hh.eigenvectorBasis (e j)).ofLp ⬝ᵥ a) ≤ _
      rw [← hpv]
      exact mul_le_of_le_one_right (h0 i) ha
    have hc : (a ⬝ᵥ G *ᵥ b)^2 ≤ (a ᵥ* G) ⬝ᵥ (a ᵥ* G) := by
      rw [dotProduct_mulVec]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a ᵥ* G) b
      simp only [sq (_ : ℝ)] at h
      rw [sq]
      exact h.trans (mul_le_of_le_one_right (dot_self_nonneg _) hb)
    rw [gram] at hc
    linarith only [hab,hc,hq]
  have ht (u : ℝ) (hu : u ∈ Icc V U) :
      ∑ i : Fin (Fintype.card ι), (if 4*u ≤ log ((i:ℝ)+1) then l i else 0) ≤ R u := by
    obtain ⟨F,hf,hr⟩ := hF u hu
    rw [← Finset.sum_filter]
    refine le_trans (tail_le (s := exp (-(2*u))) (fun i _ j _ => hv i j) (fun i _ j _ => hw i j)
      (fun i hi => ?_) (exp_pos _) hf) (le_trans (le_of_eq ?_) hr)
    · have hi := (Finset.mem_filter.mp hi).2
      refine (rank_le hl h0 h1 i).trans ?_
      rw [← exp_natCast_mul,one_div,← exp_log (show 0 < (i:ℝ)+1 by positivity),← exp_neg]
      refine exp_le_exp.mpr ?_
      push_cast
      linarith only [hi]
    · rw [← exp_add]
      ring_nf
  have hk := layer h0 h1 hε hV hU hn hR ht
  rw [hs]
  have hg := gibbs h0 h1 hε hV
  linarith only [hk,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
