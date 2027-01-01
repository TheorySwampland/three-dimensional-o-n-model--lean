module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical.Enumeration

/-! Averaging an arbitrary bounded Borel test over the finite
enumerations at each graph size still gives a bounded Borel test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical

open Network Network.Flow Finset
open Slot (Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} (t : Table.Map (Local F u)) (w : Local F u)

def mean : ℝ :=
  (Fintype.card (Order w):ℝ)⁻¹ * ∑ e : Order w, t (reorder w e)

theorem measurable : Measurable (mean t) := by
  let f := Function.extend (Subtype.val (p := Slot.ValidLocal F u)) (fun x => t x) (fun _ => (0:ℝ))
  have hf : Measurable f :=
    (MeasurableEmbedding.subtypeVal (Slot.measurableSet_validLocal F u)).measurable_extend
      (Table.measurable t) measurable_const
  let g (a : Family) := (Fintype.card (Equiv.Perm (Fin a.1)):ℝ)⁻¹ *
    ∑ e : Equiv.Perm (Fin a.1), f ⟨a.1,a.2 ∘ e⟩
  have hg : Measurable g := by
    refine measurable_family fun n => ?_
    change Measurable (fun x : Fin n → Item => (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ *
      ∑ e : Equiv.Perm (Fin n), f ⟨n,x ∘ e⟩)
    refine Measurable.mul measurable_const (Finset.measurable_sum _ fun e _ => ?_)
    exact hf.comp ((measurable_mk n).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)))
  have he : mean t = g ∘ Subtype.val := by
    funext a
    refine congrArg (_ * ·) (sum_congr rfl fun e _ => ?_)
    exact (Subtype.val_injective.extend_apply (fun x => t x) (fun _ => (0:ℝ)) (reorder a e)).symm
  rw [he]
  exact hg.comp measurable_subtypeVal

theorem bound : ‖mean t w‖ ≤ ‖t‖ := by
  have hp : 0 < (Fintype.card (Order w):ℝ) := by positivity
  rw [mean,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun e _ => Table.norm_eval_le t (reorder w e))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

def test : Table.Map (Local F u) := Table.ofBound (mean t) (measurable t) ‖t‖ (bound t)

def pull : Table.Map (Local F u) →L[ℝ] Table.Map (Local F u) :=
  LinearMap.mkContinuous
    { toFun := test
      map_add' := fun a b => Table.ext fun w => by
        change mean (a+b) w = mean a w + mean b w
        change (Fintype.card (Order w):ℝ)⁻¹ * ∑ e : Order w, (a (reorder w e) + b (reorder w e)) = _
        rw [sum_add_distrib,mul_add]; rfl
      map_smul' := fun c a => Table.ext fun w => by
        change mean (c • a) w = c * mean a w
        change (Fintype.card (Order w):ℝ)⁻¹ * ∑ e : Order w, c * a (reorder w e) = _
        rw [← mul_sum,mul_left_comm]; rfl }
    1 (fun a => by rw [one_mul]; exact (Table.norm_le (norm_nonneg a)).mpr (bound a))

theorem pull_bound : ‖pull (F := F) (u := u)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]
    exact (Table.norm_le (norm_nonneg a)).mpr (bound a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical
end
