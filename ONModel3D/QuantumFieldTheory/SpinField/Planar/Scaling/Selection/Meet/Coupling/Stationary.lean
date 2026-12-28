module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Backward prediction over a stable or neutral potential. A
stationary reading fixes the finite detector coordinates. A separate
rescaling controls the reverse propagation on unstable modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

open Green Resolvent Real Filter Finset
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : E →L[ℝ] E} {C : F →L[ℝ] F} {D : F →L[ℝ] X}

/-- Backward prediction on a graph over a forward mode. This also
applies to a neutral mode. -/
def pull (A : E →L[ℝ] E) (C : F →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E F F C).comp ((ContinuousLinearMap.compL ℝ E E F).flip A)

theorem pull_bound (hA : ‖A‖ ≤ 1) (C : F →L[ℝ] F) : ‖pull A C‖ ≤ ‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro J
  change ‖C.comp (J.comp A)‖ ≤ _
  exact (C.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((J.opNorm_comp_le A).trans (mul_le_of_le_one_right (norm_nonneg _) hA)) (norm_nonneg _))

theorem solve [CompleteSpace F] (hA : ‖A‖ ≤ 1) (hC : ‖C‖ < 1) (B : E →L[ℝ] F) :
    ∃ J : E →L[ℝ] F, ∀ x, J x = B x + C (J (A x)) := by
  let U := Units.oneSub (pull A C) ((pull_bound hA C).trans_lt hC)
  have he : U.inv B - C.comp ((U.inv B).comp A) = B :=
    DFunLike.congr_fun U.val_inv B
  exact ⟨U.inv B,fun x => sub_eq_iff_eq_add.mp (DFunLike.congr_fun he x)⟩

/-- The chosen detector separates stationary variations over the
neutral potential modes. No observation of the other modes is used. -/
def Separates (I : X →L[ℝ] E) (B : E →L[ℝ] F) (C : F →L[ℝ] F) (D : F →L[ℝ] X) : Prop :=
  ∀ x d, d = B (I x) + C d → D d = 0 → x = 0

theorem stationary [CompleteSpace F] [FiniteDimensional ℝ X]
    {I : X →L[ℝ] E} {B : E →L[ℝ] F} (hC : ‖C‖ < 1) (hD : Separates I B C D) :
    ∃ (J : X →L[ℝ] F) (e : X ≃L[ℝ] X),
      (∀ x, J x = B (I x) + C (J x)) ∧ ∀ x, D (J x) = e x := by
  obtain ⟨J,hJ⟩ := solve (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)) hC (B.comp I)
  let T := D.comp J
  have hinj : Function.Injective T.toLinearMap := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hD (x-y) (J (x-y)) (hJ (x-y))
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr hxy
  let e := (T.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
  exact ⟨J,e,hJ,fun _ => rfl⟩

/-- Reverse propagation on the unstable potential coordinates and
the signed posterior together. Only the reading component is rescaled. -/
def backward (A : E →L[ℝ] E) (B : E →L[ℝ] F) (C : F →L[ℝ] F) (c : ℝ) :=
  (A.comp (ContinuousLinearMap.fst ℝ E F)).prod
    ((c • B).comp (ContinuousLinearMap.fst ℝ E F) + C.comp (ContinuousLinearMap.snd ℝ E F))

theorem backward_apply (A : E →L[ℝ] E) (B : E →L[ℝ] F) (C : F →L[ℝ] F) (c : ℝ) (x : E × F) :
    backward A B C c x = (A x.1,c • B x.1 + C x.2) := rfl

theorem backward_bound (B : E →L[ℝ] F) {r c : ℝ} (hc : 0 ≤ c)
    (hA : ‖A‖ ≤ r) (hBC : c*‖B‖ + ‖C‖ ≤ r) : ‖backward A B C c‖ ≤ r := by
  have hr := (norm_nonneg _).trans hA
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  have h₁ : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [backward_apply,Prod.norm_def]
  refine max_le ((A.le_opNorm_of_le h₁).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) ?_
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hBC (norm_nonneg _)))
  rw [norm_smul_of_nonneg hc,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (B.le_opNorm_of_le h₁) hc) (C.le_opNorm_of_le h₂)

/-- An arbitrarily large potential-to-reading coupling is compatible
with a strict backward contraction. -/
theorem rescale {ρ : ℝ} (hρ : 0 < ρ) (hA : ‖A‖ ≤ exp (-ρ)) (hC : ‖C‖ < 1)
    (B : E →L[ℝ] F) :
    ∃ γ > (0:ℝ), γ ≤ ρ ∧ ∃ c > (0:ℝ), ‖backward A B C c‖ ≤ exp (-γ) := by
  obtain ⟨r,hr,hu⟩ := exists_between (max_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hρ)) hC)
  obtain ⟨he,hc⟩ := max_lt_iff.mp hr
  have hp := (exp_pos _).trans he
  have ht := Real.log_lt_log (exp_pos _) he
  rw [Real.log_exp] at ht
  let c := (r-‖C‖)/(1+‖B‖)
  have hv : 0 < c := div_pos (sub_pos.mpr hc) (by positivity)
  refine ⟨-log r,neg_pos.mpr (Real.log_neg hp hu),by linarith only [ht],c,hv,?_⟩
  rw [neg_neg,Real.exp_log hp]
  apply backward_bound B hv.le (hA.trans he.le)
  have hh : c * (1+‖B‖) = r-‖C‖ := div_mul_cancel₀ _ (by positivity)
  linarith only [hh,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling
