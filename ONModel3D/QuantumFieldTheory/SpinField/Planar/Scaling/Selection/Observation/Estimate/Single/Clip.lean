module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Clip.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Clip

/-! Strict one-ended decay makes the error of the punctured
reference smaller than the reciprocal separation, with an arbitrary
constant. The same truncation level is used in both components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Recovery.Layer.Match (Colors VectorTest)

def Step (b : ℕ) (M C : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ L : ℝ, 0 ≤ L → ∀ X : Fin 2 → Observable, Colors X →
    (∀ i, IsBoundedObservable (X i)) → (∀ i, DependsOn (X i) (box l : Set Site)) →
    (∀ i, prediction (X i) l ≤ L) →
      ∃ Y, VectorTest (box (b*l)) Y ∧ (∀ i σ, |Y i σ| ≤ M*L) ∧
        ∀ i, prediction ((X-Y) i) (b*l) ≤ (2*C*b)⁻¹ * L

theorem step (ht : Current.BoundedTwist) {C : ℝ} (hC : 0 < C) :
    ∃ b : ℕ, 16 ≤ b ∧ ∃ M : ℝ, 0 < M ∧ Step b M C := by
  obtain ⟨σ,U,K,hσ,_,_,hp,_⟩ := Thin.power ht
  obtain ⟨A,hA,ha⟩ := heatedPinning ht
  obtain ⟨d,hd,hd',hsmall,hbound⟩ :=
    Displacement.ratio_choice (by linarith : 0 < σ) (by linarith : 1 < 2*σ)
      U K (Real.sqrt C * A)
  have hq : A*A*(8*(U*(5/(d:ℝ))^σ)^2) ≤ (2*C*((2*d:ℕ):ℝ))⁻¹ := by
    rw [Real.rpow_one,mul_mul_mul_comm (Real.sqrt C) A (Real.sqrt C) A,
      Real.mul_self_sqrt hC.le,mul_assoc C] at hbound
    apply le_of_mul_le_mul_left _ hC
    refine hbound.trans_eq ?_
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast
    field_simp
  refine ⟨2*d,by omega,A*A,mul_pos hA hA,fun l hl L hL X hx hf hs hu => ?_⟩
  have hgap : 8*l < 2*d*l := Nat.mul_lt_mul_of_pos_right (by omega) hl
  have hw := Displacement.wall_response hp hl hd hd'
  have hh := Hole.hole_of_cross (by omega : 4*l+1 < 2*d*l) hw hsmall
  have hv := ha betaChi NonGaussian.Threshold.betaChi_pos.le le_rfl l hl
  have hM : 0 ≤ A*A*L := by positivity
  refine ⟨_,clipped_local (by omega : l < 2*d*l) hM hx hf hs,
    fun _ _ => Trim.clip_bound hM _,fun i => ?_⟩
  obtain ⟨Y,hY,_,hb,hr,_,_⟩ := Trim.clip_step hl hgap hA hA hv.1 (hv.2 _ (by omega))
    hh (hf i) (hs i)
  refine (clipped_compare (by omega : 1 ≤ 2*d*l) (hf i)
    ((hs i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))) hY
    (fun τ => (hb τ).trans (mul_le_mul_of_nonneg_left (hu i) (by positivity))) hM).trans ?_
  exact hr.trans (mul_le_mul hq (hu i) (prediction_nonneg _ _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
