module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Amplify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import UniqueCFT.Entropy.Kosaki.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compressing to the upper-left entry gives exactly the variational
score of the original pair. Normalizing the matrix vacuum contributes
the same additive constant on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}
open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand scaledReference scaledReference_integral)
open Relative (score_term bounded)

theorem entry_score (M : VonNeumannAlgebra H) (x Ω : H) (ha : 0 < a) :
    score (S.rows M) (expect (S.put 0 0 x)) (expect (S.pair Ω Ω)) a =
      score M (expect x) (expect Ω) a := by
  refine le_antisymm (ciSup_le fun T => ?_) (ciSup_le fun X => ?_)
  · refine le_trans ?_ (le_ciSup (bounded M x Ω ha) ⟨_,S.entry_mem T.property 0 0⟩)
    rw [score_term,score_term]
    have h₁ : adjoint (S.put 0 0) (T.val (S.put 0 0 x)) = S.entry T.val 0 0 x := rfl
    have hs : star T.val ∈ S.rows M := star_mem T.property
    have h₂ : adjoint (S.put 0 0) (star T.val (S.pair Ω Ω)) = star (S.entry T.val 0 0) Ω := by
      have he : S.entry (star T.val) 0 0 = star (S.entry T.val 0 0) := by
        simp only [Relative.Slot.entry,star_eq_adjoint,adjoint_comp,adjoint_adjoint,comp_assoc]
      rw [Relative.Slot.pair,map_add,S.entry_put hs,S.entry_put hs,← he]
      simp [Fin.sum_univ_two,S.take_put]
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (S.take_norm 0 0 (T.val (S.put 0 0 x))) 2
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) (S.take_norm 0 0 (star T.val (S.pair Ω Ω))) 2
    rw [h₁] at h₃
    rw [h₂] at h₄
    rw [← adjoint_inner_right,h₁]
    exact sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left h₃ ha.le) h₄) _
  · refine le_trans (le_of_eq ?_) (le_ciSup (bounded _ _ _ ha) ⟨_,S.left_mem X.property 0 0⟩)
    rw [score_term,score_term,S.star_left,S.left_put,ite_eq_left rfl,S.left_pair,
      S.put_norm,S.put_norm,S.put_inner]
    simp

private def trial (M : VonNeumannAlgebra H) (x Ω : H) (t : ℝ) (X : ↥M) :=
  2 * (expect x X.val).re - (t * (expect x (star X.val * X.val)).re +
    (expect Ω (X.val * star X.val)).re)

private def half {M : VonNeumannAlgebra H} (X : ↥M) : ↥M :=
  ⟨((1/2:ℝ):ℂ) • X.val,M.toStarSubalgebra.smul_mem X.property _⟩

private theorem half_surjective (M : VonNeumannAlgebra H) : Function.Surjective (half (M := M)) := by
  intro X
  refine ⟨⟨(2:ℂ) • X.val,M.toStarSubalgebra.smul_mem X.property _⟩,Subtype.ext ?_⟩
  change ((1/2:ℝ):ℂ) • (2:ℂ) • X.val = _
  rw [smul_smul]
  norm_num

private theorem ratio (M : VonNeumannAlgebra H) (x Ω : H) (t : ℝ) (X : ↥M) :
    (1/2) * trial M x (unit • Ω) t X = trial M x Ω (t/(1/2)) (half X) := by
  rw [trial,trial,score_term,score_term]
  have h₁ : (half X).val x = ((1/2:ℝ):ℂ) • X.val x := rfl
  have h₂ : star (half X).val Ω = ((1/2:ℝ):ℂ) • star X.val Ω := by
    change star (((1/2:ℝ):ℂ) • X.val) Ω = _
    rw [star_smul,RCLike.star_def,Complex.conj_ofReal,smul_apply]
  rw [h₁,h₂,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.map_smul_of_tower,norm_smul,Real.norm_of_nonneg unit_pos.le,
    mul_pow,unit_square,norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  ring

theorem reference_score (M : VonNeumannAlgebra H) (x Ω : H) (ha : 0 < a) :
    score M (expect x) (expect (unit • Ω)) a = scaledReference (score M (expect x) (expect Ω)) (1/2) a := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  rw [scaledReference]
  refine le_antisymm (ciSup_le fun X => ?_) ?_
  · rw [le_inv_mul_iff₀ hp]
    exact (ratio M x Ω a X).trans_le (le_ciSup (bounded M x Ω (div_pos ha hp)) _)
  rw [inv_mul_le_iff₀ hp]
  refine ciSup_le fun X => ?_
  obtain ⟨Y,rfl⟩ := half_surjective M X
  exact (ratio M x Ω a Y).symm.trans_le
    (mul_le_mul_of_nonneg_left (le_ciSup (bounded M x _ ha) Y) hp.le)

theorem entry_relative (hi : IntegrableOn (integrand (score M (expect x) (expect Ω))) (Ioi 0)) :
    relative (S.rows M) (expect (S.put 0 0 x)) (expect (reference S Ω)) =
      relative M (expect x) (expect Ω) - Real.log (1/2) := by
  refine Eq.trans ?_ (scaledReference_integral hi (show (0:ℝ) < 1/2 by norm_num)).2
  have hr : reference S Ω = S.pair (unit • Ω) (unit • Ω) := by
    rw [reference,Relative.Slot.pair,Relative.Slot.pair,smul_add,
      ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower]
  unfold UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.relative UniqueCFT.Entropy.Kosaki.entropyIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hr,integrand,integrand,entry_score S _ _ _ ht,reference_score _ _ _ ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
