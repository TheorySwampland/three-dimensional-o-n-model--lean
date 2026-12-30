module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integrated tail of the reference Schmidt list controls
the entropy of any dominated diagonal with a separate term for its
actual mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Real MeasureTheory Set Matrix Event
open Equator.Prior.Amplitude.Schmidt
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy (trace_eq)

variable {n : ℕ} {r : Fin n → ℝ} {V U C b : ℝ}

def Reserve (r : Fin n → ℝ) (V C : ℝ) : Prop :=
  ∃ (U : ℝ) (R : ℝ → ℝ), V ≤ U ∧ log n ≤ 4*U ∧ IntervalIntegrable R volume V U ∧
    (∀ u ∈ Icc V U, rankTail r u ≤ R u) ∧ 8 * (∫ u in V..U, R u) ≤ C

theorem Reserve.pay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : VonNeumannAlgebra H} {x : H} (hr : Reserve r V C) (hf : Factor F)
    (S : Spectrum F (Fin n)) (hb : 0 ≤ b) (hl : ∀ i, S.weights x i ≤ b * r i) (hV : 0 ≤ V) :
    entropy F x ≤ ‖x‖^2 * (9*V + exp (-V)) + b * C := by
  obtain ⟨U,R,hU,hn,hR,ht,hc⟩ := hr
  refine (weighted hf S hb hl hV hU hn hR ht).trans (add_le_add le_rfl ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hb

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def list (G : Matrix ι κ ℝ) : Fin (Fintype.card ι) → ℝ :=
  (posSemidef_self_mul_conjTranspose G).isHermitian.eigenvalues₀

theorem tail (G : Matrix ι κ ℝ) (hG : pair G G = 1) {u : ℝ} {F : Matrix ι κ ℝ}
    (hf : Nuclear F (exp u)) :
    rankTail (list G) u ≤ pair (G - F) (G - F) + 2 * exp (-u) := by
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
  have hev (i) : (G * Gᴴ) *ᵥ v i = l i • v i := by
    rw [← hle]
    exact hh.mulVec_eigenvectorBasis (e i)
  have hv (i j) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp hh.eigenvectorBasis.orthonormal (e i) (e j)
    rw [dot_inner] at h
    simpa only [e.injective.eq_iff] using h
  have hw (i j) : (v i ᵥ* G) ⬝ᵥ (v j ᵥ* G) = if i = j then l i else 0 := by
    rw [Equator.Prior.Amplitude.Schmidt.gram,hev,dotProduct_smul,hv,smul_eq_mul]
    split_ifs with h
    · rw [h,mul_one]
    exact mul_zero _
  change rankTail l u ≤ _
  rw [rankTail,← Finset.sum_filter]
  refine le_trans (tail_le (s := exp (-(2*u))) (fun i _ j _ => hv i j) (fun i _ j _ => hw i j)
    (fun i hi => ?_) (exp_pos _) hf) (le_of_eq ?_)
  · have hi := (Finset.mem_filter.mp hi).2
    refine (rank_le hl h0 h1 i).trans ?_
    rw [← exp_natCast_mul,one_div,← exp_log (show 0 < (i:ℝ)+1 by positivity),← Real.exp_neg]
    refine exp_le_exp.mpr ?_
    push_cast
    linarith only [hi]
  rw [← Real.exp_add]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
