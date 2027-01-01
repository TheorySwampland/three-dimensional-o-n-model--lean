module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near.Finish

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near

open Finset Network Network.Flow Filter
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid chargeSet)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open scoped Classical Topology
open UniqueCFT.Report (Law)
open Precision.Activity (residue size_residue)

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m r : ℕ} {Ω : Type*}
    {Δ C u σ α d J : ℝ} {F : Frame κ}
    (S : Step F u Δ σ m A Θ) (X : Exterior Ω A (Mass F u) m)
local notation "G" => Mass F u
local notation "Sites" => Active m S.r

def arrange (H : ∀ s j k, Result S X r C α d J s j k) : Bundle A G m r S.r where
  sweep s j i := if hi : i ∈ s.val then
    let k := s.val.equivFin ⟨i,hi⟩
    collapse (H s j k).pass (input S.mark (j k))
    else collapse (Pass.join 0) 0
  silent s j i hi := by rw [dite_eq_right hi]; rfl

theorem arrange_site (H : ∀ s j k, Result S X r C α d J s j k)
    (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card) :
    (arrange S X H).sweep s j (site s.val k) =
      collapse (H s j k).pass (input S.mark (j k)) := by
  simp only [arrange,dite_eq_left (site_mem s.val k)]
  have he : s.val.equivFin ⟨site s.val k,site_mem s.val k⟩ = k :=
    s.val.equivFin.apply_symm_apply k
  rw [he]

def fee (J : ℝ) := (Fintype.card (Grid m) : ℝ) *
    (‖fun a => ∑ θ, ∑ s : Sites, ∑ j : Fin s.val.card → Mode A,
      ‖S.weights.coefficient a θ s.val j‖ *
        (J * ‖input (E := Mass F u) S.mark‖)‖ * 2)

theorem limit (hJ : 0 ≤ J) (H : ∀ s j k, Result S X r C α d J s j k) :
    ((arrange S X H).adjustment S.weights).fee ≤ fee S J := by
  let b := arrange S X H
  have ht (s : Sites) (j : Fin s.val.card → Mode A) (i : Grid m) (w : Recovery.Letter.Word A m) :
      ‖(b.sweep s j i).edit w‖ ≤ J * ‖input (E := Mass F u) S.mark‖ := by
    by_cases hi : i ∈ s.val
    · obtain ⟨k,rfl⟩ : ∃ k, site s.val k = i :=
        ⟨s.val.equivFin ⟨i,hi⟩,congrArg Subtype.val (s.val.equivFin.symm_apply_apply ⟨i,hi⟩)⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      rw [show b = arrange S X H from rfl,arrange_site,collapse_edit,mul_assoc]
      exact ((H s j k).limit w _).trans (mul_le_mul_of_nonneg_left
        ((input S.mark (j k)).le_of_opNorm_le (norm_le_pi_norm _ _) y) hJ)
    rw [b.silent_edit s j hi,norm_zero]
    positivity
  unfold Adjustment.fee fee
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ zero_le_two) (by positivity)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  refine le_trans ?_ (norm_le_pi_norm _ a)
  rw [Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  change ‖b.edit S.weights i w a‖ ≤ _
  rw [Bundle.edit]
  refine (norm_sum_le _ _).trans (sum_le_sum fun θ _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun s _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ht s j i w) (norm_nonneg _)

theorem assemble [Nonempty A] (hJ : 0 ≤ J) (hC : 0 < C) (h : ∀ s j k, Nonempty (Result S X r C α d J s j k)) :
    ∃ b : Bundle A G m r S.r, (b.adjustment S.weights).fee ≤ fee S J ∧
      (∀ ω i, b.Represents S.mark i (X.source ω i) (X.base ω) (X.variation ω i) (X.test ω)) ∧
      ∀ z (v : Children A G m), (∀ i, size (v i) ≤ z) → b.Priced S.weights v C α (2*(width m:ℝ)^(Δ-d)*z) := by
  let H := fun s j k => (h s j k).some
  let b := arrange S X H
  refine ⟨b,limit S X hJ H,fun ω i s j => ?_,fun z v hv θ s j i hi => ?_⟩
  · by_cases hi : i ∈ s.val
    · obtain ⟨k,rfl⟩ : ∃ k, site s.val k = i :=
        ⟨s.val.equivFin ⟨i,hi⟩,congrArg Subtype.val (s.val.equivFin.symm_apply_apply ⟨i,hi⟩)⟩
      simp only [b,arrange_site,collapse_edit,collapse_output]
      exact (H s j k).observe ω
    rw [inactive i _ (X.centered ω i) _ _ hi,b.silent_output s j hi,_root_.zero_apply,map_zero]
    simp only [b.silent_edit s j hi,_root_.zero_apply,mul_zero,sum_const_zero,zero_add]
  obtain ⟨k,rfl⟩ : ∃ k, site s.val k = i :=
    ⟨s.val.equivFin ⟨i,hi⟩,congrArg Subtype.val (s.val.equivFin.symm_apply_apply ⟨i,hi⟩)⟩
  rw [show b = arrange S X H from rfl,arrange_site,collapse_output]
  refine ((H s j k).price θ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv _) (mul_nonneg zero_le_two
      (Real.rpow_pos_of_pos (mesh_pos _) _).le)) (chargeSet_pos hC _).le)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near
end
