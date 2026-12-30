module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Ensemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Angular digit estimates in a finite axial field. A bound depending
on the whole volume suffices here, since the digit limit is taken
before any volume or mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum

open MeasureTheory StatisticalMechanics Real
open LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Prior.Volume (Config haar)
open Equator.Plane.Weight (shift shift_apply change_shift Comparison factor comparison)
open Equator.Plane.Angle (turn preserved)
open Turn (ensemble tilted)

variable {Λ : Finset Site}

private def rotate (x : Site) (t : ℝ) : Config ≃ₜ Config :=
  Homeomorph.piCongrRight fun i => if i = x then turn t else Homeomorph.refl _

private theorem rotate_apply (x : Site) (t : ℝ) (σ : Config) :
    rotate x t σ = Plane.Weight.move x t σ := by
  funext y
  change (if y = x then turn t else Homeomorph.refl _) (σ y) = _
  by_cases hy : y = x
  · subst y; simp [Plane.Weight.move]
  rw [ite_eq_right hy,Plane.Weight.move,Function.update_of_ne hy]
  rfl

private theorem rotate_preserving (x : Site) (t : ℝ) :
    MeasurePreserving (rotate x t) haar haar := by
  let F (i : Site) : Spin 2 → Spin 2 := ⇑(if i = x then turn t else Homeomorph.refl _)
  have h (i) : MeasurePreserving (F i) (sphereLaw 2) (sphereLaw 2) := by
    unfold F
    split
    · exact preserved _
    exact MeasurePreserving.id _
  have he := Measure.infinitePi_map_pi (fun _ : Site => sphereLaw 2)
    (f := F) fun i => (h i).measurable
  rw [show (fun i => (sphereLaw 2).map (F i)) = (fun _ : Site => sphereLaw 2) from
    funext fun i => (h i).map_eq] at he
  exact ⟨(rotate _ _).measurable,he⟩

private theorem projection (f : ↥Λ → ℝ) (x : Site) (t : ℝ) (η : Pattern 2 Λ) :
    exp (LeeYang.projection f 0 η) ≤ exp (factor (∑ i, |f i|) * |t|) *
      exp (LeeYang.projection f 0 (shift Λ x t η)) := by
  have hs : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd (i : ↥Λ) : ‖(η i).val - (shift Λ x t η i).val‖ ≤ 2*π*|t| := by
    rw [shift_apply]
    split
    · rw [norm_sub_rev]
      exact Plane.Angle.norm_sub _ _
    rw [sub_self,norm_zero]
    positivity
  rw [← exp_add,exp_le_exp,← sub_le_iff_le_add,LeeYang.projection,LeeYang.projection,
    ← Finset.sum_sub_distrib,factor,abs_of_nonneg hs]
  calc
    _ ≤ ∑ i, |f i| * (2*π*|t|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le
        ((η i).val - (shift Λ x t η i).val) 0).trans (hd i)) (abs_nonneg _)
    _ = 2*π*(∑ i, |f i|)*|t| := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := by gcongr; norm_num

private theorem compare (f : ↥Λ → ℝ) (x : Site) (t : ℝ) (σ : Config) :
    (tilted f).f σ ≤ exp (factor (betaChi + ∑ i, |f i|) * |t|) * (tilted f).f (rotate x t σ) := by
  let η := read Λ σ
  have hs : read Λ (rotate x t σ) = shift Λ x t η := by
    funext i
    rw [shift_apply,rotate_apply,LayerBridge.Exterior.read,Plane.Weight.move]
    by_cases h : i.val = x
    · simp [h,η,LayerBridge.Exterior.read]
    rw [Function.update_of_ne h,ite_eq_right h]
    rfl
  have hw : weight betaChi Λ 0 η ≤ exp (factor betaChi * |t|) * weight betaChi Λ 0 (shift Λ x t η) :=
    (change_shift η x t).compare betaChi (incidentBonds Λ)
  have hp : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht : factor (betaChi + ∑ i, |f i|) * |t| =
      factor betaChi * |t| + factor (∑ i, |f i|) * |t| := by
    simp only [factor,abs_of_nonneg hp,abs_of_nonneg betaChi_pos.le,
      abs_of_nonneg (add_nonneg betaChi_pos.le hp)]
    ring
  simp only [tilted,hs]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos (Current.Twist.continuous_action f)).le
  rw [Current.Twist.weight_action,Current.Twist.weight_action,ht,exp_add,mul_mul_mul_comm]
  exact mul_le_mul hw (projection f x t η) (exp_pos _).le
    (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem shift_estimate (f : ↥Λ → ℝ) (x : Site) :
    Comparison (ensemble (tilted f)) x (betaChi + ∑ i, |f i|) := by
  have hi := Equator.Prior.Volume.integrable (tilted f).continuous haar
  have hp (σ) := ((tilted f).pos σ).le
  refine comparison hi hp measurable_id (Plane.Weight.event hi hp measurable_id ?_) ?_
  · rw [Measure.map_id]; rfl
  intro t
  exact ⟨rotate x t,rotate_preserving x t,(rotate x t).measurableEmbedding,
    rotate_apply x t,compare f x t⟩

theorem converges (f : ↥Λ → ℝ) (U : Finset UniqueCFT.Entropy.Sweep.Site) :
    Plane.Converges (Plane.data (ensemble (tilted f))) U :=
  Plane.converges (β := betaChi + ∑ i, |f i|) (fun i =>
    (Plane.Weight.Comparison.pair (i := i) (shift_estimate f _)).finite
      (Plane.Weight.price_nonneg _ _)) U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum
end
