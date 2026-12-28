module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distribute a low coordinate over the selected children of one
parent. The inverse propagation cost is divided by the number of
children, while the full lifted response is bounded before summing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

open Finset

variable {𝕜 E V Y I : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Moving a representative inside the parent is harmless provided
its projected action is within half of the identity. -/
theorem correction (P : V →L[𝕜] E) (S : E →L[𝕜] V) (h : ‖1 - P.comp S‖ ≤ 1/2) :
    ∃ W : E →L[𝕜] E, (∀ x, P (S (W x)) = x) ∧ ‖W‖ ≤ 2 := by
  let U := 1 - P.comp S
  have hu : ‖U‖ < 1 := h.trans_lt (by norm_num)
  let W := Units.oneSub U hu
  have he (x : E) : P (S (W.inv x)) = x := by
    have hw : (1 - U) (W.inv x) = x := DFunLike.congr_fun W.val_inv x
    rwa [show 1 - U = P.comp S from sub_sub_cancel _ _] at hw
  refine ⟨W.inv, he, W.inv.opNorm_le_bound (by norm_num) fun x => ?_⟩
  have hh := (U.le_opNorm (W.inv x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖W.inv x - P (S (W.inv x))‖ ≤ _ at hh
  rw [he] at hh
  linarith only [hh, norm_le_norm_sub_add (W.inv x) x]

/-- The forward lift need not be bounded on all child arrays.
Only its explicit formula on the selected representatives is used. -/
theorem distribute [Fintype I] [Nonempty I] (P : V →L[𝕜] E)
    (S : I → E →L[𝕜] V) (L : Y ≃L[𝕜] E) (A : (I → Y) →L[𝕜] V)
    {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ i, ‖S i‖ ≤ C) (hp : ∀ i, ‖1 - P.comp (S i)‖ ≤ 1/2)
    (hl : ∀ x, ‖L.symm x‖ ≤ (Fintype.card I : ℝ) * C * ‖x‖)
    (ha : ∀ y, A y = ∑ i, S i (L (y i))) :
    ∃ R : E →L[𝕜] (I → Y), (∀ x, P (A (R x)) = x) ∧
      ‖R‖ ≤ 2 * C ∧ ‖A.comp R‖ ≤ 2 * C := by
  choose W hw hn using fun i => correction P (S i) (hp i)
  let k := Fintype.card I
  have hk : (k : ℝ) ≠ 0 := by unfold k; positivity
  have hk' : (k : 𝕜) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let R : E →L[𝕜] (I → Y) :=
    ContinuousLinearMap.pi fun i => (k:𝕜)⁻¹ • (L.symm.toContinuousLinearMap.comp (W i))
  have hR (x : E) (i : I) : R x i = (k:𝕜)⁻¹ • L.symm (W i x) := rfl
  have hA (x : E) : A (R x) = (k:𝕜)⁻¹ • ∑ i, S i (W i x) := by
    rw [ha, Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [hR, map_smul, L.apply_symm_apply, map_smul]
  have hw' (x : E) (i : I) : ‖W i x‖ ≤ 2 * ‖x‖ :=
    ((W i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _))
  refine ⟨R, fun x => ?_, R.opNorm_le_bound (by positivity) fun x => ?_,
    (A.comp R).opNorm_le_bound (by positivity) fun x => ?_⟩
  · rw [hA, map_smul, map_sum]
    simp only [hw, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul 𝕜]
    exact inv_smul_smul₀ hk' _
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * C * ‖x‖)).mpr fun i => ?_
    rw [hR, norm_smul, norm_inv, RCLike.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hl _) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
    rw [mul_assoc (k:ℝ), inv_mul_cancel_left₀ hk, mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw' x i) hc
  · rw [ContinuousLinearMap.comp_apply, hA, norm_smul, norm_inv, RCLike.norm_natCast]
    have hB (i : I) : ‖S i (W i x)‖ ≤ 2 * C * ‖x‖ := by
      rw [mul_comm 2 C, mul_assoc]
      exact ((S i).le_opNorm _).trans
        (mul_le_mul (hs i) (hw' x i) (norm_nonneg _) hc)
    have hb := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => hB i)
    rw [sum_const, card_univ, nsmul_eq_mul] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans_eq
      (inv_mul_cancel_left₀ hk _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
