module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Raw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The raw and the predicted preparations have the same exterior
readings. Replacing the latter by the former in the removal therefore
changes only the uniform bound on the preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress Stress.Fixed Stress.Fixed.Construction NonGaussian
open Equator.Rigid (axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low sampleMesh)
open Selection.Network.Eliminate.Wall (column column_basis)
open Selection.Letter.Packet.Field.Plane (chamber)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} {S : LatticeFamily} {c : Spacing}
    {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (R : Spacing)
    (e : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))

include hν in
private theorem prepare_wall {X : Ω → ℝ} (h : IsBoundedObservable X) (r : ℕ) :
    fromWall r (center ν (mean turn X)) = center ν (mean turn (fromWall r X)) := by
  have ht : fromWall r (mean turn X) = mean turn (fromWall r X) := by
    funext σ
    change (∫ τ, (Fintype.card Group3:ℝ)⁻¹ * ∑ a, X (turn a τ) ∂_) = _
    rw [integral_const_mul,integral_finsetSum _ fun a _ => (turn_bounded h a).integrable _]
    exact congrArg ((Fintype.card Group3:ℝ)⁻¹ * ·) (sum_congr rfl fun a _ =>
      turn_average a _ h.1 σ)
  have hm := turnMean_bounded h
  have he : ∫ σ, mean turn X σ ∂ν.toMeasure = ∫ σ, fromWall r (mean turn X) σ ∂ν.toMeasure :=
    StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν)
      (box (r-1)) (hm.integrable ν)
  rw [← ht]
  funext σ
  change (∫ τ, (mean turn X τ - ∫ ξ, mean turn X ξ ∂ν.toMeasure) ∂_) = _
  rw [integral_sub (hm.integrable _) (integrable_const _),integral_const,probReal_univ,one_smul,he]
  rfl

theorem rawAt_wall (i : ℕ) (a : I → ℝ) :
    fromWall (2*i) (rawAt hν hS R e F i a) = lowAt hν hS R e F i a :=
  prepare_wall hν (column e (fun j => Window.inside hS (axialUnit hν)
    (sampleMesh R i) i (F j)) (∑ j, a j • e j)).property.1 _

theorem rawAt_bound : ∃ B > (0:ℝ), ∀ i (a : I → ℝ) σ, |rawAt hν hS R e F i a σ| ≤ B*‖a‖ := by
  choose b hb using fun j => (F j).property.2.1
  let C := ∑ j, |b j|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2*C+1,by positivity,fun i a σ => ?_⟩
  rw [rawAt_eq]
  have hx (τ : Ω) : |∑ j, a j * (Window.inside hS (axialUnit hν) (sampleMesh R i) i (F j)).val τ| ≤
      C*‖a‖ := by
    unfold C
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,mul_comm]
    exact mul_le_mul (inside_abs hS _ _ _ _ (abs_nonneg (b j))
      (fun ω => (hb j ω).trans (le_abs_self _)) τ) (norm_le_pi_norm a j)
      (abs_nonneg _) (abs_nonneg _)
  refine (center_bound (mean_bound hx) σ).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem rawAt_removal {B C η : ℝ} {i m : ℕ} {coef : (Ω → ℝ) → I → ℝ}
    (hm : 2 ≤ m) (hb : ∀ a σ, |rawAt hν hS R e F i a σ| ≤ B*‖a‖)
    (hr : Removal (Even ν) i (m*i) C η (lowAt hν hS R e F i) coef) :
    Removal (Even ν) i (m*i) (max B C) η (rawAt hν hS R e F i) coef := by
  have hs : 2*i ≤ m*i := Nat.mul_le_mul_right i hm
  refine ⟨fun a => (rawAt_even hν hS R e F i a).2.measurable,fun a σ => ?_,
    fun a => (rawAt_support hν hS R e F i a).mono
      (Finset.coe_subset.mpr (Cut.box_subset (by omega))),
    fun X hX hX' hx => ?_,fun X hX hX' hx => ?_⟩
  · exact (hb a σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hr.coef_le X hX hX' hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (prediction_nonneg X i))
  · refine le_trans (le_of_eq ?_) (hr.rest X hX hX' hx)
    let Y := rawAt hν hS R e F i (coef X)
    have hy : IsBoundedObservable Y := Even.bounded (rawAt_even hν hS R e F i _)
    have hw : IsBoundedObservable (fromWall (2*i) Y) := hy.gibbsAverage _
    rw [← rawAt_wall]
    change prediction (X-Y) (m*i) = prediction (X-fromWall (2*i) Y) (m*i)
    rw [prediction_eq_gibbsAverage (hX'.sub hy).1,prediction_eq_gibbsAverage (hX'.sub hw).1]
    refine integral_congr_ae (.of_forall fun σ => congrArg abs ?_)
    change (∫ τ, (X τ-Y τ) ∂_) = ∫ τ, (X τ-fromWall (2*i) Y τ) ∂_
    rw [integral_sub (hX'.integrable _) (hy.integrable _),
      integral_sub (hX'.integrable _) (hw.integrable _)]
    exact congrArg (_ - ·) (congrFun (gibbsAverage_tower
      (Cut.box_subset (Nat.sub_le_sub_right hs 1)) hy) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
