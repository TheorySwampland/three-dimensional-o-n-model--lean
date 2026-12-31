module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Price

/-! Only the distinguished child uses the uncompressed activity.
For every other child, use the two parts of the magnetic reading
at its own nearest-neighbor scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid gap nearest nearest_le_one)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open scoped Classical

variable {A E Θ κ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {Δ C D M u σ α : ℝ} {F : Frame κ}

def input (mark : Fin 2 → A → ℝ) (j : Mode A) : (A → E) →L[ℝ] E :=
  ∑ a, Report.read mark a j • ContinuousLinearMap.proj a

theorem input_le (mark : Fin 2 → A → ℝ) (j : Mode A) (v : A → E) :
    ‖input mark j v‖ ≤ max 1 ‖mark‖ * size v := by
  rw [input,_root_.sum_apply,size,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  change ‖Report.read mark a j • v a‖ ≤ _
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  cases j with
  | inl k => exact ((norm_le_pi_norm _ a).trans (norm_le_pi_norm mark k)).trans (le_max_right _ _)
  | inr c =>
    change ‖if c = a then (1:ℝ) else 0‖ ≤ _
    split
    · rw [norm_one]
      exact le_max_left _ _
    rw [norm_zero]
    exact le_max_of_le_right (norm_nonneg _)

theorem root_price (P : Fourier m A Θ Δ C) (mark : Fin 2 → A → ℝ)
    (hC : 0 < C) (hΔ : Δ ≤ 3) (hα : 0 ≤ α) (s : Finset (Grid m)) (i : Grid m)
    (θ : Θ) (j : Mode A) (v : A → E) :
    ‖P.z θ i j‖ * ‖input mark j v‖ ≤
      ((width m:ℝ)^Δ * size v) * charge (C * max 1 ‖mark‖) α s i := by
  have hb := mesh_pos m
  have hz : ‖P.z θ i j‖ ≤ C * (width m:ℝ)^(Δ-3) := by
    cases j with
    | inl l => exact P.slope θ i l
    | inr a =>
      refine (P.remainder θ i a).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [sq]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hb _).le
        (Real.rpow_le_one_of_one_le_of_nonpos (mesh_one m) (sub_nonpos.mpr hΔ))
  have hs : 0 ≤ size v := sum_nonneg fun _ _ => norm_nonneg _
  have hn := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (nearest_pos s i)
    (nearest_le_one (Packing.gap m) s i) (neg_nonpos.mpr hα)
  refine (mul_le_mul hz (input_le mark j v) (norm_nonneg _)
    ((norm_nonneg _).trans hz)).trans ?_
  rw [charge,Real.rpow_sub hb,Real.rpow_ofNat,← mul_assoc ((width m:ℝ)^Δ * size v)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hn)
  exact le_of_eq (by ring)

variable {S : Step F u Δ σ m A Θ}

theorem other_price (h : S.Estimate D α) (hM : 0 < M) (θ : Θ) (s : Finset (Grid m))
    (i : Grid m) (j : Mode A) (U : A → Mass F u)
    (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M) :
    let n := S.grading.select s i (grow j)
    ‖S.weights.z θ i j‖ * (‖S.combined S.op.base U n j‖ *
      (tile F m n).val^(-Placement.loss F S.η.val)) ≤
      charge (2*S.cost D M α) α s i := by
  let n := S.grading.select s i (grow j)
  let z := (S.scalar S.op.base U,U)
  let L := (tile F m n).val^(-Placement.loss F S.η.val)
  have hL : 0 ≤ L := (Real.rpow_pos_of_pos (tile F _ _).property _).le
  have he (b : Bool) : ‖S.weights.z θ i j‖ * ‖S.op.part S.mark n j b S.op.base z‖ * L ≤
      charge (S.cost D M α) α s i := by
    have hu' := ((S.op.part S.mark n j b S.op.base).le_opNorm_of_le hu).trans
      (mul_le_mul_of_nonneg_right (h.uniform.part _ _ _) hM.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)) hL).trans
      ((h.site hM.le θ s i j b).trans (mul_le_of_le_one_left
        (charge_pos _ _ (h.cost_pos hM)).le (reduction_le m h.gap b)))
  dsimp only
  rw [charge_double,two_mul,Step.combined,Fintype.sum_bool,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (norm_nonneg _)) hL).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (he true) (he false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
