module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Motion
public import UniqueCFT.Analysis.Modular.Logarithm.Score
public import UniqueCFT.Entropy.FiniteChain.Score
public import UniqueCFT.Entropy.WordRay
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.Tactic.Linarith

/-! The relative entropy of two vector states is the expected negative
modular logarithm of the pair in one of its four copies. For the commutant
the same pair is read in the transposed copy, with time reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (resValue gap entropy resValue_eq)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem linear_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    2 * (⟪a, b⟫_ℂ).re - (t * ‖b‖ ^ 2 + c) ≤ ‖a‖ ^ 2 / t := by
  rw [le_div_iff₀ ht]
  have h₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a b)
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht.le
  have h₃ := mul_nonneg hc ht.le
  linarith only [h₂,h₃,sq_nonneg (‖a‖ - t * ‖b‖)]

private theorem score_term (M : VonNeumannAlgebra H) (ψ Ω : H) (t : ℝ) (X : ↥M) :
    2 * (expect ψ X.val).re - (t * (expect ψ (star X.val * X.val)).re +
      (expect Ω (X.val * star X.val)).re) =
    2 * (⟪ψ, X.val ψ⟫_ℂ).re - (t * ‖X.val ψ‖ ^ 2 + ‖star X.val Ω‖ ^ 2) := by
  have h₁ : (expect ψ (star X.val * X.val)).re = ‖X.val ψ‖ ^ 2 := by
    change (⟪ψ, star X.val (X.val ψ)⟫_ℂ).re = _
    rw [star_eq_adjoint, adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (expect Ω (X.val * star X.val)).re = ‖star X.val Ω‖ ^ 2 := by
    change (⟪Ω, X.val (star X.val Ω)⟫_ℂ).re = _
    rw [← adjoint_inner_left, ← star_eq_adjoint]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h₁, h₂]
  rfl

namespace Slot

variable (S : Slot H K) {M : VonNeumannAlgebra H} {ψ Ω : H} (h : Regular M ψ Ω)

private theorem take_norm (i k : Fin 2) (z : K) : ‖adjoint (S.put i k) z‖ ≤ ‖z‖ := by
  by_cases hz : adjoint (S.put i k) z = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  have he : ‖adjoint (S.put i k) z‖ ^ 2 ≤ ‖adjoint (S.put i k) z‖ * ‖z‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), adjoint_inner_left]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [S.put_norm, mul_comm]
  rw [sq] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hz)

theorem resValue_score {t : ℝ} (ht : 0 < t) :
    resValue (S.space h) (S.put 1 0 ψ) t = score M (expect ψ) (expect Ω) t := by
  rw [space, resValue_eq (S.cyclic h) (S.cyclic' h) _ ht, score]
  have hb : BddAbove (range fun X : ↥M => 2 * (expect ψ X.val).re -
      (t * (expect ψ (star X.val * X.val)).re + (expect Ω (X.val * star X.val)).re)) := by
    refine ⟨‖ψ‖ ^ 2 / t,forall_mem_range.mpr fun X => ?_⟩
    rw [score_term]
    exact linear_bound _ _ ht (sq_nonneg _)
  have hb' : BddAbove (range fun T : ↥(S.rows M) => 2 * (⟪S.put 1 0 ψ, T.val (S.pair ψ Ω)⟫_ℂ).re -
      (t * ‖T.val (S.pair ψ Ω)‖ ^ 2 + ‖star T.val (S.pair ψ Ω)‖ ^ 2)) :=
    ⟨_,forall_mem_range.mpr fun T => linear_bound _ _ ht (sq_nonneg _)⟩
  refine le_antisymm (ciSup_le fun T => ?_) (ciSup_le fun X => ?_)
  · refine le_trans ?_ (le_ciSup hb ⟨_,S.entry_mem T.property 1 0⟩)
    rw [score_term]
    have h₁ : adjoint (S.put 1 0) (T.val (S.pair ψ Ω)) = S.entry T.val 1 0 ψ := by
      rw [pair, map_add, S.entry_put T.property, S.entry_put T.property]
      simp [Fin.sum_univ_two, S.take_put]
    have hs : star T.val ∈ S.rows M := star_mem T.property
    have h₂ : adjoint (S.put 0 1) (star T.val (S.pair ψ Ω)) = star (S.entry T.val 1 0) Ω := by
      have he : S.entry (star T.val) 0 1 = star (S.entry T.val 1 0) := by
        simp only [entry, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
      rw [pair, map_add, S.entry_put hs, S.entry_put hs, ← he]
      simp [Fin.sum_univ_two, S.take_put]
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (S.take_norm 1 0 (T.val (S.pair ψ Ω))) 2
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) (S.take_norm 0 1 (star T.val (S.pair ψ Ω))) 2
    rw [h₁] at h₃
    rw [h₂] at h₄
    rw [← adjoint_inner_right, h₁]
    linarith only [mul_le_mul_of_nonneg_left h₃ ht.le,h₄]
  · refine le_trans (le_of_eq ?_) (le_ciSup hb' ⟨_,S.left_mem X.property 1 0⟩)
    rw [score_term, S.star_left, S.left_pair, S.left_pair, S.put_norm, S.put_norm, S.put_inner]
    simp

/-- The relative entropy as a modular logarithm. -/
theorem relative_eq (hψ : ‖ψ‖ = 1) :
    relative M (expect ψ) (expect Ω) = entropy (S.space h) (S.put 1 0 ψ) :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    change score M (expect ψ) (expect Ω) t - 1/(1+t) = _
    rw [gap, S.resValue_score h ht, S.put_norm, hψ, one_pow]

theorem integrable_iff (hψ : ‖ψ‖ = 1) :
    IntegrableOn (integrand (score M (expect ψ) (expect Ω))) (Ioi 0) ↔
      IntegrableOn (gap (S.space h) (S.put 1 0 ψ)) (Ioi 0) :=
  integrableOn_congr_fun (fun t ht => by
    change score M (expect ψ) (expect Ω) t - 1/(1+t) = _
    rw [gap, S.resValue_score h ht, S.put_norm, hψ, one_pow]) measurableSet_Ioi

theorem flip_rows : S.flip.rows M.commutant = (S.rows M).commutant := by
  refine le_antisymm (fun T hT => VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_)
    S.commutant_le
  have he : A = ∑ i, ∑ j, S.left i j (S.entry A i j) := by
    refine S.ext fun j k x => ?_
    rw [S.entry_put hA]
    simp only [sum_apply, S.left_put, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (S.flip.mem_rows.mp hT i j _ (by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact S.entry_mem hA i j)).symm

/-- The pair read by the commutant runs backwards. -/
theorem flip_flow (t : ℝ) (z : K) : S.flip.flow h.symm t z = S.flow h (-t) z := by
  have he : S.flip.space h.symm = (S.space h).symplComp := by
    refine StandardSubspace.ext ?_
    change localSpace (S.flip.rows M.commutant) (S.pair ψ Ω) = _
    rw [S.flip_rows]
    exact localSpace_commutant (S.cyclic h)
  change motion (S.flip.space h.symm) t z = motion (S.space h) (-t) z
  rw [he, motion_complement]

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
